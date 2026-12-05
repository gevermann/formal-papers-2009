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

public import Papers.arxiv_0910_4716.NilpotencyDegree
public import Papers.arxiv_0910_4716.RelativeCommutativity

import PaperLib.GroupTheory.Commutator.CommutingProbability
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Weakened Nilpotency Degree Bounds, Repairs, Counterexamples, and Witnesses

Formalization of Section 4 ("Weakening some bounds") of Rezaei and Russo, together with the
compiling counterexamples and sharp repairs for Theorem 4.3 (iii) at `n = 1` and intended-domain
non-vacuity witnesses on infinite compact Hausdorff groups. All results are proved under standard
Lean axioms.

## Main declarations

- Upper central series and left-normed commutator helpers:
  `upperCentralSeries_eq_top_iff_isNilpotent_and_nilpotencyClass_le`,
  `isMulCommutative_quotient_upperCentralSeries_iff`,
  `not_isMulCommutative_quotient_upperCentralSeries_of_ne_top`,
  `upperCentralSeries_eq_bot_of_center_eq_bot`,
  `leftIteratedComm_mem_upperCentralSeries`,
  `iteratedElemCommutator_eq_one_of_le_upperCentralSeries`,
  `iteratedElemCommutator_eq_one_of_quotient_upperCentralSeries_eq_top`.
- Non-nilpotent and trivial-center bounds (Corollaries 4.1 and 4.2):
  `nilpotencyDegree_le_of_upperCentralSeries_ne_top`,
  `nilpotencyDegree_le_of_not_nilpotent_class_le`,
  `commutativityDegree_le_half_of_nontrivial_of_center_eq_bot`,
  `nilpotencyDegree_le_of_nontrivial_of_center_eq_bot`,
  `dihedralThree_center_measure_ne_zero`.
- Relative `n`-th nilpotency degree characterizations and sharp repairs (Theorem 4.3):
  `relNilpotencyDegree_eq_one_of_le_upperCentralSeries`,
  `relNilpotencyDegree_eq_one_of_quotient_upperCentralSeries_eq_top`,
  `relNilpotencyDegree_le_of_quotient_upperCentralSeries_ne_top`,
  `relNilpotencyDegree_le_of_not_isMulCommutative_or_quotient`,
  `relNilpotencyDegree_le_of_not_isNilpotent_quotient`.
- Counterexamples to Theorem 4.3 (iii) at `n = 1` and intended-domain witnesses:
  `dihedralFour_zpowers_r_counterexample_thm43_iii`,
  `dihedralFour_zpowers_r_cor28_proof_witness`,
  `dihedralThree_zpowers_sr_counterexample_thm43_iii`,
  `circle_prod_dihedralFour_counterexample_thm43_iii`,
  `pi_nat_dihedralThree_cor42_witness`,
  `circle_prod_dihedralEight_thm43_ii_witness`,
  `circle_prod_dihedralThree_thm43_iii_witness`.

## Source correspondence

`main.tex` (arXiv:0910.4716v4, Section 4, lines 485–538):
- Corollary 2.8 (ii) proof witness (lines 302–305):
  `dihedralFour_zpowers_r_cor28_proof_witness`.
- Corollary 4.1 (lines 490–497): `nilpotencyDegree_le_of_upperCentralSeries_ne_top`,
  `nilpotencyDegree_le_of_not_nilpotent_class_le`.
- Corollary 4.2 (lines 502–509): `commutativityDegree_le_half_of_nontrivial_of_center_eq_bot`,
  `nilpotencyDegree_le_of_nontrivial_of_center_eq_bot`,
  `dihedralThree_center_measure_ne_zero`, `pi_nat_dihedralThree_cor42_witness`.
- Theorem 4.3 (i) (lines 517, 525): `relNilpotencyDegree_eq_one_of_le_upperCentralSeries`.
- Theorem 4.3 (ii) (lines 518–519, 527–531):
  `relNilpotencyDegree_eq_one_of_quotient_upperCentralSeries_eq_top`,
  `circle_prod_dihedralEight_thm43_ii_witness`.
- Theorem 4.3 (iii) (lines 520–522, 533–538):
  `relNilpotencyDegree_le_of_quotient_upperCentralSeries_ne_top`,
  `relNilpotencyDegree_le_of_not_isMulCommutative_or_quotient`,
  `relNilpotencyDegree_le_of_not_isNilpotent_quotient`,
  `dihedralFour_zpowers_r_counterexample_thm43_iii`,
  `dihedralThree_zpowers_sr_counterexample_thm43_iii`,
  `circle_prod_dihedralFour_counterexample_thm43_iii`,
  `circle_prod_dihedralThree_thm43_iii_witness`.

## Formalization notes

- At `main.tex:520–522` (Theorem 4.3 (iii)), the bound `d^{(n)}(H, G) ≤ (2^(n+2) - 3) / 2^(n+2)`
  is stated for all `n ≥ 1` assuming `H ≰ Z(G)` and `H / K` not nilpotent of class at most
  `n - 1` (with `K = Z(G) ∩ H`), relying in the proof (`L533–538`) on Corollary 4.1 at
  `n - 1`. At `n = 1`, `n - 1 = 0`, and any proper closed abelian subgroup `H ≰ Z(G)` has
  nontrivial `H / K` (hence not nilpotent of class `≤ 0`), while `d^{(1)}(H, G)` can exceed
  `5 / 8` (e.g. `3 / 4` on `DihedralGroup 4` and `Circle × DihedralGroup 4`, and `2 / 3` on
  `DihedralGroup 3`). Repaired cleanly for `2 ≤ n`, and for all `1 ≤ n` when `¬ IsNilpotent
  (H ⧸ K)` (or `n = 1 → ¬ IsMulCommutative H`).
- At `main.tex:507` (proof of Corollary 4.2), the assertion `μ_G(Z(G)) = 0` holds for infinite
  compact groups with trivial center, whereas finite nontrivial groups with trivial center satisfy
  `μ_G(Z(G)) = 1 / |G| > 0` (e.g. `1 / 6` on `DihedralGroup 3`). Corollary 4.2 itself remains true
  for all nontrivial compact Hausdorff groups with trivial center by parity of `|G| + 1` and the
  odd-order commuting-probability bound.
- At `main.tex:303–305` (proof of Corollary 2.8 (ii)), the intermediate bound `μ_H(K) ≤ 1 / 4`
  fails for abelian `H` with `|H : K| = 2` (e.g. `μ_H(K) = 1 / 2` on `DihedralGroup 4` with
  `H = Subgroup.zpowers (.r 1)`), and `(1 / 2) + (1 / 2) * (1 / 4) = 5 / 8 ≠ 3 / 4`. Using
  `μ_H(K) ≤ 1 / 2` instead yields `(1 / 2) + (1 / 2) * (1 / 2) = 3 / 4`, keeping Corollary
  2.8 (ii) true and sharp.
-/

public section
namespace Papers.arxiv_0910_4716
open MeasureTheory Set
open scoped commutatorElement

/-! ### 1. Upper central series and left-normed commutator lemmas -/

section UpperCentralSeriesHelpers

/-- A group `G` has `Subgroup.upperCentralSeries G n = ⊤` if and only if `G` is nilpotent of
nilpotency class at most `n`, avoiding the junk value `Group.nilpotencyClass = 0` on
non-nilpotent groups. -/
theorem upperCentralSeries_eq_top_iff_isNilpotent_and_nilpotencyClass_le
    (G : Type*) [Group G] (n : ℕ) :
    Subgroup.upperCentralSeries G n = ⊤ ↔
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨hnil, hle⟩ ↦ ?_⟩
  · have : Group.IsNilpotent G := ⟨⟨n, h⟩⟩
    exact ⟨this, (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le (G := G)).mp h⟩
  · have : Group.IsNilpotent G := hnil
    exact (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le (G := G)).mpr hle

/-- The quotient `G ⧸ Subgroup.upperCentralSeries G m` is commutative if and only if
`Subgroup.upperCentralSeries G (m + 1) = ⊤`. -/
theorem isMulCommutative_quotient_upperCentralSeries_iff (G : Type*) [Group G] (m : ℕ) :
    IsMulCommutative (G ⧸ Subgroup.upperCentralSeries G m) ↔
      Subgroup.upperCentralSeries G (m + 1) = ⊤ := by
  refine ⟨fun hcomm ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun htop ↦ ⟨⟨fun a b ↦ ?_⟩⟩⟩
  · rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    have hq : QuotientGroup.mk' (Subgroup.upperCentralSeries G m) ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm' _ _
    rwa [← QuotientGroup.ker_mk' (Subgroup.upperCentralSeries G m), MonoidHom.mem_ker]
  · refine Quotient.inductionOn₂' a b fun x y ↦ ?_
    have hx : x ∈ Subgroup.upperCentralSeries G (m + 1) := htop ▸ Subgroup.mem_top x
    have hcomm_mem := (Subgroup.mem_upperCentralSeries_succ_iff).mp hx y
    have hq : QuotientGroup.mk' (Subgroup.upperCentralSeries G m) ⁅x, y⁆ = 1 :=
      (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr hcomm_mem
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq
    exact hq

/-- If `1 ≤ n` and `Subgroup.upperCentralSeries G n ≠ ⊤`, then `G ⧸ Z_{n-1}(G)` is
noncommutative. -/
theorem not_isMulCommutative_quotient_upperCentralSeries_of_ne_top (G : Type*) [Group G]
    {n : ℕ} (hn : 1 ≤ n) (hnot : Subgroup.upperCentralSeries G n ≠ ⊤) :
    ¬ IsMulCommutative (G ⧸ Subgroup.upperCentralSeries G (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [isMulCommutative_quotient_upperCentralSeries_iff] using hnot

/-- If `Subgroup.center G = ⊥`, then every term `Subgroup.upperCentralSeries G n` is trivial. -/
theorem upperCentralSeries_eq_bot_of_center_eq_bot (G : Type*) [Group G]
    (hZ : Subgroup.center G = ⊥) (n : ℕ) : Subgroup.upperCentralSeries G n = ⊥ := by
  induction n with
  | zero => exact Subgroup.upperCentralSeries_zero G
  | succ n ih =>
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_upperCentralSeries_succ_iff, ih] at hx
    have hxZ : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y ↦
      (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hx y))).symm
    exact hZ ▸ hxZ

/-- If `H ≤ Subgroup.upperCentralSeries G n`, then every `(j + 1)`-fold left-normed commutator
of elements of `H` lies in `Subgroup.upperCentralSeries G (n - j)` whenever `j ≤ n`. -/
theorem leftIteratedComm_mem_upperCentralSeries {G : Type*} [Group G] {H : Subgroup G}
    {n : ℕ} (hH : H ≤ Subgroup.upperCentralSeries G n) :
    ∀ {j : ℕ}, j ≤ n → ∀ f : Fin (j + 1) → H,
      Group.leftIteratedComm j (fun i ↦ (f i : G)) ∈ Subgroup.upperCentralSeries G (n - j)
  | 0, _, f => by simpa [Group.leftIteratedComm_zero] using hH (f 0).2
  | j + 1, hj, f => by
    rw [Group.leftIteratedComm_succ]
    have hih := leftIteratedComm_mem_upperCentralSeries hH (Nat.le_of_succ_le hj)
      (fun i ↦ f i.castSucc)
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub, Subgroup.mem_upperCentralSeries_succ_iff] at hih
    exact hih (f (Fin.last (j + 1)) : G)

/-- If `1 ≤ n` and `H ≤ Subgroup.upperCentralSeries G n`, then `iteratedElemCommutator n h g = 1`
for all `h : Fin n → H` and `g : G`. -/
theorem iteratedElemCommutator_eq_one_of_le_upperCentralSeries {G : Type*} [Group G]
    {H : Subgroup G} {n : ℕ} (hn : 1 ≤ n) (hH : H ≤ Subgroup.upperCentralSeries G n)
    (h : Fin n → H) (g : G) :
    Group.iteratedElemCommutator n (fun i ↦ (h i : G)) g = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Group.iteratedElemCommutator_succ]
  have hmem := leftIteratedComm_mem_upperCentralSeries hH (Nat.le_succ m) h
  rw [show m + 1 - m = 1 from by omega, Subgroup.upperCentralSeries_one] at hmem
  exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hmem g).symm

/-- If `1 ≤ n` and `H ⧸ (Z(G) ∩ H)` is nilpotent of class at most `n - 1`, then
`iteratedElemCommutator n h g = 1` for all `h : Fin n → H` and `g : G`. -/
theorem iteratedElemCommutator_eq_one_of_quotient_upperCentralSeries_eq_top {G : Type*}
    [Group G] {H : Subgroup G} {n : ℕ} (hn : 1 ≤ n)
    (hquot : Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (n - 1) = ⊤)
    (h : Fin n → H) (g : G) :
    Group.iteratedElemCommutator n (fun i ↦ (h i : G)) g = 1 := by
  let K : Subgroup H := (Subgroup.center G).subgroupOf H
  let π := QuotientGroup.mk' K
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.sub_self, Subgroup.upperCentralSeries_zero] at hquot
    have h0_mem : (π (h 0) : H ⧸ K) ∈ (⊥ : Subgroup (H ⧸ K)) := hquot ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h0_mem
    have h0Z : (h 0 : G) ∈ Subgroup.center G := Subgroup.mem_subgroupOf.mp h0_mem
    rw [Group.iteratedElemCommutator_one]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp h0Z g).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hgt
    have hquot' : Subgroup.upperCentralSeries (H ⧸ K) (m + 1) = ⊤ := by
      simpa using hquot
    have htop : (⊤ : Subgroup (H ⧸ K)) ≤ Subgroup.upperCentralSeries (H ⧸ K) (m + 1) :=
      hquot'.symm.le
    have hcomm_q : Group.leftIteratedComm (m + 1) (fun i ↦ π (h i)) = 1 := by
      rw [Group.leftIteratedComm_succ]
      exact iteratedElemCommutator_eq_one_of_le_upperCentralSeries (Nat.succ_pos m) htop
        (fun i ↦ ⟨π (h i.castSucc), trivial⟩) (π (h (Fin.last (m + 1))))
    rw [← MonoidHom.map_leftIteratedComm π (m + 1) h, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk'] at hcomm_q
    have hZ : Group.leftIteratedComm (m + 1) (fun i ↦ (h i : G)) ∈ Subgroup.center G := by
      rw [show (fun i ↦ (h i : G)) = fun i ↦ H.subtype (h i) from rfl,
        ← MonoidHom.map_leftIteratedComm H.subtype (m + 1) h]
      exact Subgroup.mem_subgroupOf.mp hcomm_q
    rw [Group.iteratedElemCommutator_succ]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hZ g).symm

end UpperCentralSeriesHelpers

/-! ### 2. Corollaries 4.1 and 4.2: non-nilpotent and trivial-center bounds -/

section Corollaries

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- **Corollary 4.1 (`main.tex:490–491`)**: if a compact Hausdorff group `G` is not nilpotent of
class at most `n` (`1 ≤ n`), then `d^{(n)}(G) ≤ (2 ^ (n + 2) - 3) / 2 ^ (n + 2)`. -/
theorem nilpotencyDegree_le_of_upperCentralSeries_ne_top {n : ℕ} (hn : 1 ≤ n)
    (hnot : Subgroup.upperCentralSeries G n ≠ ⊤) :
    nilpotencyDegree n G ≤ ((2 : ℝ) ^ (n + 2) - 3) / (2 : ℝ) ^ (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnc : ¬ IsMulCommutative (G ⧸ Subgroup.upperCentralSeries G m) := by
    simpa using not_isMulCommutative_quotient_upperCentralSeries_of_ne_top G hn hnot
  have : T2Space (G ⧸ Subgroup.upperCentralSeries G m) :=
    t2Space_quotient (isClosed_upperCentralSeries G m)
  have hd_le : commutativityDegree (G ⧸ Subgroup.upperCentralSeries G m) ≤ 5 / 8 :=
    commutativityDegree_le_five_eighths_of_not_isMulCommutative hnc
  have h34 := nilpotencyDegree_succ_le_quotient_upperCentralSeries G m
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hstep : nilpotencyDegree (m + 1) G ≤ (1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m - 1 + 5 / 8) :=
    h34.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine hstep.trans_eq ?_
  rw [show m + 1 + 2 = m + 3 from by omega]
  field_simp
  ring

/-- Corollary 4.1 phrased in terms of `Group.IsNilpotent` and `Group.nilpotencyClass`. -/
theorem nilpotencyDegree_le_of_not_nilpotent_class_le {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ (Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n)) :
    nilpotencyDegree n G ≤ ((2 : ℝ) ^ (n + 2) - 3) / (2 : ℝ) ^ (n + 2) :=
  nilpotencyDegree_le_of_upperCentralSeries_ne_top hn
    (mt (upperCentralSeries_eq_top_iff_isNilpotent_and_nilpotencyClass_le G n).mp hnot)

/-- Base case (`n = 1`) for Corollary 4.2: any nontrivial compact Hausdorff group `G` with
trivial center satisfies `d(G) ≤ 1 / 2` (holding both in the infinite case via `μ_G(Z(G)) = 0`
and in the finite case via parity of `|G| + 1` and the odd-order commuting-probability bound). -/
theorem commutativityDegree_le_half_of_nontrivial_of_center_eq_bot [Nontrivial G]
    (hZ : Subgroup.center G = ⊥) : commutativityDegree G ≤ 1 / 2 := by
  by_cases hinf : Infinite G
  · have hq_inf : Infinite (G ⧸ Subgroup.center G) :=
      Infinite.of_injective (QuotientGroup.mk' (Subgroup.center G)) fun a b hab ↦ by
        have h1 : a⁻¹ * b ∈ Subgroup.center G := QuotientGroup.eq.mp hab
        rw [hZ, Subgroup.mem_bot, inv_mul_eq_one] at h1
        exact h1
    have hZ_zero : (borelHaar G).real (Subgroup.center G : Set G) = 0 :=
      closedSubgroup_measure_eq_zero_of_infinite_quotient (Subgroup.center G) (isClosed_center G)
    linarith [commutativityDegree_le_half_add_half_center G]
  · have hfin : Finite G := not_infinite_iff_finite.mp hinf
    have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one
      (isClosed_compl_iff.mp (Set.toFinite ({1} : Set G)ᶜ).isClosed)
    rw [commutativityDegree_eq_commProb]
    have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    rcases Nat.even_or_odd (Nat.card G) with heven | hodd
    · have hconj := Group.two_mul_card_conjClasses_le_card_add_card_center (G := G)
      have hcardZ : Nat.card ↥(Subgroup.center G) = 1 := by
        rw [hZ]; exact Subgroup.card_bot
      rw [hcardZ] at hconj
      obtain ⟨k, hk⟩ := heven
      have hconj' : 2 * Nat.card (ConjClasses G) ≤ Nat.card G := by omega
      have hq : commProb G ≤ 1 / 2 := by
        rw [commProb_def', div_le_div_iff₀ hG_pos two_pos]
        exact_mod_cast (by linarith : Nat.card (ConjClasses G) * 2 ≤ 1 * Nat.card G)
      simpa using (show ((commProb G : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) by exact_mod_cast hq)
    · have hnc : ¬ IsMulCommutative G := fun hcomm ↦ by
        have htop : Subgroup.center G = ⊤ := eq_top_iff.mpr fun x _ ↦
          Subgroup.mem_center_iff.mpr fun y ↦ @mul_comm' G _ hcomm y x
        exact (bot_ne_top : (⊥ : Subgroup G) ≠ ⊤) (hZ ▸ htop)
      have h11 := commProb_le_eleven_twenty_sevenths_of_odd_card_of_not_isMulCommutative hodd hnc
      simpa using (show ((commProb G : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) by
        exact_mod_cast h11.trans (by norm_num : (11 / 27 : ℚ) ≤ 1 / 2))

/-- **Corollary 4.2 (`main.tex:502–503`)**: if `G` is a nontrivial compact Hausdorff group with
trivial center, then `d^{(n)}(G) ≤ (2 ^ n - 1) / 2 ^ n` for every `1 ≤ n`. -/
theorem nilpotencyDegree_le_of_nontrivial_of_center_eq_bot [Nontrivial G]
    (hZ : Subgroup.center G = ⊥) {n : ℕ} (hn : 1 ≤ n) :
    nilpotencyDegree n G ≤ ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hZm : Subgroup.upperCentralSeries G m = ⊥ :=
    upperCentralSeries_eq_bot_of_center_eq_bot G hZ m
  have : T2Space (G ⧸ Subgroup.upperCentralSeries G m) :=
    t2Space_quotient (isClosed_upperCentralSeries G m)
  let e : G ⧸ Subgroup.upperCentralSeries G m ≃ₜ* G :=
    (Subgroup.quotientContinuousMulEquivOfEq hZm).trans
      { toFun := QuotientGroup.lift ⊥ (MonoidHom.id G) fun _ hx ↦ Subgroup.mem_bot.mp hx
        invFun := QuotientGroup.mk' ⊥
        left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := map_mul _
        continuous_toFun :=
          (QuotientGroup.isQuotientMap_mk (⊥ : Subgroup G)).continuous_iff.mpr continuous_id
        continuous_invFun := QuotientGroup.continuous_mk }
  have hd_le : commutativityDegree (G ⧸ Subgroup.upperCentralSeries G m) ≤ 1 / 2 := by
    rw [commutativityDegree_congr e]
    exact commutativityDegree_le_half_of_nontrivial_of_center_eq_bot hZ
  have h34 := nilpotencyDegree_succ_le_quotient_upperCentralSeries G m
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hstep : nilpotencyDegree (m + 1) G ≤ (1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m - 1 + 1 / 2) :=
    h34.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine hstep.trans_eq ?_
  field_simp
  ring

end Corollaries

/-! ### 3. Theorem 4.3: relative nilpotency characterizations and sharp repairs -/

section Theorem43

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Theorem 4.3 (i) (`main.tex:517`)**: if `1 ≤ n` and `H ≤ Z_n(G)` for a closed subgroup `H`
of a compact group `G`, then `d^{(n)}(H, G) = 1`. -/
theorem relNilpotencyDegree_eq_one_of_le_upperCentralSeries (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : 1 ≤ n)
    (hle : H ≤ Subgroup.upperCentralSeries G n) : relNilpotencyDegree n H hH = 1 := by
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have huniv : relCommutingTuples n H = Set.univ := by
    ext ⟨h, g⟩
    simp only [mem_relCommutingTuples_iff, mem_univ, iff_true]
    exact iteratedElemCommutator_eq_one_of_le_upperCentralSeries hn hle h g
  rw [relNilpotencyDegree_def, huniv, borelHaar_real_univ]

/-- **Theorem 4.3 (ii) (`main.tex:518–519`)**: if `1 ≤ n` and `H / (Z(G) ∩ H)` is nilpotent of
class at most `n - 1`, then `d^{(n)}(H, G) = 1`. -/
theorem relNilpotencyDegree_eq_one_of_quotient_upperCentralSeries_eq_top (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : 1 ≤ n)
    (hquot : Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (n - 1) = ⊤) :
    relNilpotencyDegree n H hH = 1 := by
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have huniv : relCommutingTuples n H = Set.univ := by
    ext ⟨h, g⟩
    simp only [mem_relCommutingTuples_iff, mem_univ, iff_true]
    exact iteratedElemCommutator_eq_one_of_quotient_upperCentralSeries_eq_top hn hquot h g
  rw [relNilpotencyDegree_def, huniv, borelHaar_real_univ]

variable [T2Space G]

/-- **Theorem 4.3 (iii), sharp `2 ≤ n` repair (`main.tex:520–522`)**: if `2 ≤ n` and
`H / (Z(G) ∩ H)` is not nilpotent of class at most `n - 1`, then
`d^{(n)}(H, G) ≤ (2 ^ (n + 2) - 3) / 2 ^ (n + 2)`. -/
theorem relNilpotencyDegree_le_of_quotient_upperCentralSeries_ne_top (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : 2 ≤ n)
    (hquot : Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (n - 1) ≠ ⊤) :
    relNilpotencyDegree n H hH ≤ ((2 : ℝ) ^ (n + 2) - 3) / (2 : ℝ) ^ (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let K : Subgroup H := (Subgroup.center G).subgroupOf H
  have hK : IsClosed (K : Set H) := isClosed_subgroupOf (isClosed_center G)
  have : T2Space (H ⧸ K) := t2Space_quotient hK
  have hquot' : Subgroup.upperCentralSeries (H ⧸ K) (m + 1) ≠ ⊤ := by simpa using hquot
  have hcor := nilpotencyDegree_le_of_upperCentralSeries_ne_top (G := H ⧸ K) (Nat.succ_pos m) hquot'
  rw [Nat.succ_eq_add_one] at hcor
  have h32 := relNilpotencyDegree_succ_le_half_add_quotient (m + 1) H hH
  have h2m : (2 : ℝ) ^ (m + 3) ≠ 0 := pow_ne_zero (m + 3) two_ne_zero
  have hstep : relNilpotencyDegree (m + 2) H hH ≤
      (1 / 2 : ℝ) * (1 + ((2 : ℝ) ^ (m + 3) - 3) / (2 : ℝ) ^ (m + 3)) :=
    h32.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
  refine hstep.trans_eq ?_
  rw [show m + 2 + 2 = (m + 3) + 1 from by omega, pow_succ]
  field_simp
  ring

/-- **Theorem 4.3 (iii), unified `1 ≤ n` repair**: for every `1 ≤ n`, if `H` is noncommutative
when `n = 1` and `H / (Z(G) ∩ H)` is not nilpotent of class at most `n - 1` when `2 ≤ n`, then
`d^{(n)}(H, G) ≤ (2 ^ (n + 2) - 3) / 2 ^ (n + 2)`. -/
theorem relNilpotencyDegree_le_of_not_isMulCommutative_or_quotient (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : 1 ≤ n)
    (hone : n = 1 → ¬ IsMulCommutative H)
    (htwo : 2 ≤ n →
      Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (n - 1) ≠ ⊤) :
    relNilpotencyDegree n H hH ≤ ((2 : ℝ) ^ (n + 2) - 3) / (2 : ℝ) ^ (n + 2) := by
  rcases eq_or_lt_of_le hn with rfl | hge
  · rw [relNilpotencyDegree_one]
    have h58 := relCommutativityDegree_le_five_eighths_of_not_isMulCommutative H hH (hone rfl)
    exact h58.trans_eq (by norm_num)
  · exact relNilpotencyDegree_le_of_quotient_upperCentralSeries_ne_top H hH hge (htwo hge)

/-- **Theorem 4.3 (iii), non-nilpotent quotient specialization**: if `1 ≤ n` and `H / (Z(G) ∩ H)`
is not nilpotent, then `d^{(n)}(H, G) ≤ (2 ^ (n + 2) - 3) / 2 ^ (n + 2)`. -/
theorem relNilpotencyDegree_le_of_not_isNilpotent_quotient (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : 1 ≤ n)
    (hnon : ¬ Group.IsNilpotent (H ⧸ (Subgroup.center G).subgroupOf H)) :
    relNilpotencyDegree n H hH ≤ ((2 : ℝ) ^ (n + 2) - 3) / (2 : ℝ) ^ (n + 2) := by
  refine relNilpotencyDegree_le_of_not_isMulCommutative_or_quotient H hH hn (fun _ hcomm ↦ ?_)
    fun _ htop ↦ hnon ⟨⟨n - 1, htop⟩⟩
  have : IsMulCommutative (H ⧸ (Subgroup.center G).subgroupOf H) :=
    ⟨⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ by
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [@mul_comm' H _ hcomm x y]⟩⟩
  exact hnon ⟨⟨1, Subgroup.upperCentralSeries_one_eq_top_iff.mpr this⟩⟩

end Theorem43

/-! ### 4. Counterexamples at `n = 1`, Corollary 4.2 proof witness, and non-vacuity -/

section CounterexamplesAndWitnesses

private lemma dihedralThree_center_eq_bot : Subgroup.center (DihedralGroup 3) = ⊥ := by
  rw [eq_bot_iff]
  rintro x hx
  rw [Subgroup.mem_center_iff] at hx
  rcases x with i | i
  · have hsr := hx (.sr 0)
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hsr
    have hi : i = 0 := by revert i; decide
    subst hi; rfl
  · have hr := hx (.r 1)
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hr
    exfalso; revert i; decide

/-- Witness for the Corollary 4.2 proof discrepancy (`main.tex:507`): on `G = DihedralGroup 3`,
`G` is a nontrivial compact Hausdorff group with trivial center, yet `μ_G(Z(G)) = 1 / 6 ≠ 0`,
while `commutativityDegree (DihedralGroup 3) = 1 / 2` still satisfies Corollary 4.2. -/
theorem dihedralThree_center_measure_ne_zero :
    let _ : TopologicalSpace (DihedralGroup 3) := ⊥
    let _ : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 3) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    Nontrivial (DihedralGroup 3) ∧
      Subgroup.center (DihedralGroup 3) = ⊥ ∧
      (borelHaar (DihedralGroup 3)).real
          (Subgroup.center (DihedralGroup 3) : Set (DihedralGroup 3)) = 1 / 6 ∧
      commutativityDegree (DihedralGroup 3) = 1 / 2 := by
  intro _ _ _
  have hZ : Subgroup.center (DihedralGroup 3) = ⊥ := dihedralThree_center_eq_bot
  have hμ : (borelHaar (DihedralGroup 3)).real
      (Subgroup.center (DihedralGroup 3) : Set (DihedralGroup 3)) = 1 / 6 := by
    rw [hZ, Subgroup.coe_bot, borelHaar_real_apply_of_discrete, Set.ncard_singleton,
      DihedralGroup.nat_card]
    norm_num
  have hd : commutativityDegree (DihedralGroup 3) = 1 / 2 := by
    rw [commutativityDegree_eq_commProb, commProb_def']
    have hconj : Nat.card (ConjClasses (DihedralGroup 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hconj, DihedralGroup.nat_card]
    norm_num
  exact ⟨⟨⟨DihedralGroup.r 0, DihedralGroup.r 1, by decide⟩⟩, hZ, hμ, hd⟩

private lemma relCommutingPairs_dihedralFour_zpowers_r_card :
    (relCommutingPairs (Subgroup.zpowers (.r (1 : ZMod 4) : DihedralGroup 4))).ncard = 24 := by
  let H := Subgroup.zpowers (.r (1 : ZMod 4) : DihedralGroup 4)
  let e : {p : ZMod 4 × DihedralGroup 4 // ⁅DihedralGroup.r p.1, p.2⁆ = 1} ≃
      ↥(relCommutingPairs H) :=
    { toFun := fun p ↦ ⟨(⟨.r p.1.1, by
          refine Subgroup.mem_zpowers_iff.mpr ⟨(p.1.1.val : ℤ), ?_⟩
          rw [DihedralGroup.r_zpow]; simp⟩, p.1.2), mem_relCommutingPairs_iff.mpr p.2⟩
      invFun := fun q ↦ ⟨(match (q.1.1 : DihedralGroup 4) with
          | .r i => i
          | .sr _ => 0, q.1.2), by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp q.1.1.2
        have hmem : ∃ i : ZMod 4, (q.1.1 : DihedralGroup 4) = .r i :=
          ⟨(k : ZMod 4), by rw [← hk, DihedralGroup.r_zpow]; simp⟩
        rcases hmem with ⟨i, hi⟩
        have hq := mem_relCommutingPairs_iff.mp q.2
        rw [hi] at hq
        simpa [hi] using hq⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨h, hh⟩, g⟩, hq⟩ ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
        have hi : h = .r (k : ZMod 4) := by rw [← hk, DihedralGroup.r_zpow]; simp
        subst hi; rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private lemma upperCentralSeries_quotient_zero_ne_top {G : Type*} [Group G] (H : Subgroup G)
    (hH_nZ : ¬ H ≤ Subgroup.center G) :
    Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (1 - 1) ≠ ⊤ := by
  let K : Subgroup H := (Subgroup.center G).subgroupOf H
  simp only [Nat.sub_self, Subgroup.upperCentralSeries_zero]
  intro hbot
  have hK_top : K = ⊤ := eq_top_iff.mpr fun h _ ↦ by
    have hm : (QuotientGroup.mk' K h : H ⧸ K) ∈ (⊥ : Subgroup (H ⧸ K)) :=
      hbot ▸ Subgroup.mem_top _
    rwa [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hm
  exact hH_nZ fun x hx ↦ Subgroup.mem_subgroupOf.mp (hK_top ▸ Subgroup.mem_top (⟨x, hx⟩ : H))

/-- Counterexample to Theorem 4.3 (iii) at `n = 1`: on `G = DihedralGroup 4` with the discrete
compact Hausdorff topology and `H = Subgroup.zpowers (.r 1)`, all standing hypotheses of
Theorem 4.3 (iii) hold (`G` is nonabelian, `H` is proper and closed, `H ≰ Z(G)`, and
`H / (Z(G) ∩ H)` is nontrivial so not nilpotent of class at most `0`), yet
`d^{(1)}(H, G) = 3 / 4 > 5 / 8 = (2 ^ (1 + 2) - 3) / 2 ^ (1 + 2)`. -/
theorem dihedralFour_zpowers_r_counterexample_thm43_iii :
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 4) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.r 1)
    let K : Subgroup H := (Subgroup.center (DihedralGroup 4)).subgroupOf H
    ¬ IsMulCommutative (DihedralGroup 4) ∧
      H ≠ ⊤ ∧
      IsClosed (H : Set (DihedralGroup 4)) ∧
      ¬ H ≤ Subgroup.center (DihedralGroup 4) ∧
      Subgroup.upperCentralSeries (H ⧸ K) (1 - 1) ≠ ⊤ ∧
      relNilpotencyDegree 1 H (isClosed_discrete _) = 3 / 4 ∧
      ((2 : ℝ) ^ (1 + 2) - 3) / (2 : ℝ) ^ (1 + 2) <
        relNilpotencyDegree 1 H (isClosed_discrete _) := by
  intro _ _ _ H K
  have hG_nc : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hsr : (.sr 0 : DihedralGroup 4) ∈ H := htop ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hsr
    have : ∀ m : ℤ, ((.r (1 : ZMod 4) : DihedralGroup 4) ^ m) ≠ .sr 0 := fun m ↦ by
      rw [DihedralGroup.r_zpow]; simp
    exact this k hk
  have hH_nZ : ¬ H ≤ Subgroup.center (DihedralGroup 4) := fun hle ↦ by
    have hr1 : (.r 1 : DihedralGroup 4) ∈ Subgroup.center (DihedralGroup 4) :=
      hle (Subgroup.mem_zpowers _)
    have hsr := Subgroup.mem_center_iff.mp hr1 (.sr 0)
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hsr
    exact absurd hsr (by decide)
  have hK_ne : Subgroup.upperCentralSeries (H ⧸ K) (1 - 1) ≠ ⊤ :=
    upperCentralSeries_quotient_zero_ne_top H hH_nZ
  have hcardH : Nat.card H = 4 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hd : relNilpotencyDegree 1 H (isClosed_discrete _) = 3 / 4 := by
    rw [relNilpotencyDegree_one, relCommutativityDegree_def, borelHaar_real_apply_of_discrete,
      relCommutingPairs_dihedralFour_zpowers_r_card, Nat.card_prod, hcardH, DihedralGroup.nat_card]
    norm_num
  refine ⟨hG_nc, hH_ne, isClosed_discrete _, hH_nZ, hK_ne, hd, ?_⟩
  rw [hd]; norm_num

/-- Witness for the Corollary 2.8 (ii) proof discrepancy (`main.tex:303–305`): on
`G = DihedralGroup 4` with `H = Subgroup.zpowers (.r 1)`, `H` is a closed abelian subgroup with
`H ≰ Z(G)`, yet `μ_H(Z(G) ∩ H) = 1 / 2 > 1 / 4` while `d(H, G) = 3 / 4`. -/
theorem dihedralFour_zpowers_r_cor28_proof_witness :
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 4) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.r 1)
    let K : Subgroup H := (Subgroup.center (DihedralGroup 4)).subgroupOf H
    IsMulCommutative H ∧
      ¬ H ≤ Subgroup.center (DihedralGroup 4) ∧
      (borelHaar H).real (K : Set H) = 1 / 2 ∧
      relCommutativityDegree H (isClosed_discrete _) = 3 / 4 := by
  intro _ _ _ H K
  obtain ⟨_, _, hH_cl, hH_nZ, _, hd, _⟩ := dihedralFour_zpowers_r_counterexample_thm43_iii
  have hcomm : IsMulCommutative H := ⟨⟨fun a b ↦ by
    obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp b.2
    apply Subtype.ext
    change (a : DihedralGroup 4) * b = (b : DihedralGroup 4) * a
    rw [← hk₁, ← hk₂, ← zpow_add, add_comm, zpow_add]⟩⟩
  have hd1 : relCommutativityDegree H (isClosed_discrete _) = 3 / 4 := by
    simpa [relNilpotencyDegree_one] using hd
  obtain ⟨_, hcard⟩ :=
    isCyclic_and_card_quotient_eq_two_of_relCommutativityDegree_eq_three_fourths H
      (isClosed_discrete _) hd1
  have hK : IsClosed (K : Set H) := isClosed_subgroupOf (isClosed_center _)
  have hμ : (borelHaar H).real (K : Set H) = 1 / 2 := by
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH_cl.isCompact
    have hen : ENat.card (H ⧸ K) = (2 : ℕ∞) := by
      rw [ENat.card_eq_coe_natCard, hcard]; rfl
    simpa using closedSubgroup_measure_eq_inv_of_index_eq K hK two_ne_zero hen
  exact ⟨hcomm, hH_nZ, hμ, hd1⟩

private lemma mem_zpowers_sr_zero_iff (x : DihedralGroup 3) :
    x ∈ Subgroup.zpowers (.sr (0 : ZMod 3) : DihedralGroup 3) ↔
      x = 1 ∨ x = .sr 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h2 : (.sr (0 : ZMod 3) : DihedralGroup 3) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left; rw [← two_mul, zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

private lemma relCommutingPairs_dihedralThree_zpowers_sr_card :
    (relCommutingPairs (Subgroup.zpowers (.sr (0 : ZMod 3) : DihedralGroup 3))).ncard = 8 := by
  let H := Subgroup.zpowers (.sr (0 : ZMod 3) : DihedralGroup 3)
  let e : {p : Bool × DihedralGroup 3 //
      ⁅(if p.1 then (1 : DihedralGroup 3) else .sr 0), p.2⁆ = 1} ≃
      ↥(relCommutingPairs H) :=
    { toFun := fun p ↦ ⟨(⟨if p.1.1 then 1 else .sr 0, by
          cases p.1.1
          · exact Subgroup.mem_zpowers _
          · exact Subgroup.one_mem _⟩, p.1.2), mem_relCommutingPairs_iff.mpr p.2⟩
      invFun := fun q ↦ ⟨(decide ((q.1.1 : DihedralGroup 3) = 1), q.1.2), by
        have hq := mem_relCommutingPairs_iff.mp q.2
        rcases (mem_zpowers_sr_zero_iff (q.1.1 : DihedralGroup 3)).mp q.1.1.2 with h1 | hsr
        · simp [h1]
        · have hne : (DihedralGroup.sr (0 : ZMod 3) : DihedralGroup 3) ≠ 1 := by decide
          rw [hsr] at hq
          simpa [hsr, hne] using hq⟩
      left_inv := fun ⟨⟨b, g⟩, _⟩ ↦ by
        have hne : (DihedralGroup.sr (0 : ZMod 3) : DihedralGroup 3) ≠ 1 := by decide
        cases b <;> simp [hne]
      right_inv := fun ⟨⟨⟨h, hh⟩, g⟩, hq⟩ ↦ by
        rcases (mem_zpowers_sr_zero_iff h).mp hh with rfl | rfl
        · rfl
        · have hne : (DihedralGroup.sr (0 : ZMod 3) : DihedralGroup 3) ≠ 1 := by decide
          simp [hne] }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- Counterexample to Theorem 4.3 (iii) at `n = 1` with trivial center: on `G = DihedralGroup 3`
and `H = Subgroup.zpowers (.sr 0)`, all standing hypotheses of Theorem 4.3 (iii) hold, yet
`d^{(1)}(H, G) = 2 / 3 > 5 / 8`. -/
theorem dihedralThree_zpowers_sr_counterexample_thm43_iii :
    let _ : TopologicalSpace (DihedralGroup 3) := ⊥
    let _ : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 3) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (.sr 0)
    let K : Subgroup H := (Subgroup.center (DihedralGroup 3)).subgroupOf H
    ¬ IsMulCommutative (DihedralGroup 3) ∧
      H ≠ ⊤ ∧
      IsClosed (H : Set (DihedralGroup 3)) ∧
      ¬ H ≤ Subgroup.center (DihedralGroup 3) ∧
      Subgroup.upperCentralSeries (H ⧸ K) (1 - 1) ≠ ⊤ ∧
      relNilpotencyDegree 1 H (isClosed_discrete _) = 2 / 3 ∧
      ((2 : ℝ) ^ (1 + 2) - 3) / (2 : ℝ) ^ (1 + 2) <
        relNilpotencyDegree 1 H (isClosed_discrete _) := by
  intro _ _ _ H K
  have hG_nc : ¬ IsMulCommutative (DihedralGroup 3) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hr1 : (.r 1 : DihedralGroup 3) ∈ H := htop ▸ Subgroup.mem_top _
    rcases (mem_zpowers_sr_zero_iff (.r 1)).mp hr1 with h1 | hsr
    · exact absurd h1 (by decide)
    · exact absurd hsr (by decide)
  have hH_nZ : ¬ H ≤ Subgroup.center (DihedralGroup 3) := fun hle ↦ by
    have hmem : (.sr 0 : DihedralGroup 3) ∈ Subgroup.center (DihedralGroup 3) :=
      hle (Subgroup.mem_zpowers _)
    rw [dihedralThree_center_eq_bot, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  have hK_ne : Subgroup.upperCentralSeries (H ⧸ K) (1 - 1) ≠ ⊤ :=
    upperCentralSeries_quotient_zero_ne_top H hH_nZ
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hd : relNilpotencyDegree 1 H (isClosed_discrete _) = 2 / 3 := by
    rw [relNilpotencyDegree_one, relCommutativityDegree_def, borelHaar_real_apply_of_discrete,
      relCommutingPairs_dihedralThree_zpowers_sr_card, Nat.card_prod, hcardH,
      DihedralGroup.nat_card]
    norm_num
  refine ⟨hG_nc, hH_ne, isClosed_discrete _, hH_nZ, hK_ne, hd, ?_⟩
  rw [hd]; norm_num

private lemma infinite_circle : Infinite Circle :=
  Infinite.of_injective (fun k : ℕ ↦ Circle.exp (1 / ((k : ℝ) + 1))) fun a b hab ↦ by
    have harg_inv : ∀ k : ℕ,
        Complex.arg ((Circle.exp (1 / ((k : ℝ) + 1)) : Circle) : ℂ) = 1 / ((k : ℝ) + 1) :=
      fun k ↦ Circle.arg_exp
        (by linarith [Real.pi_pos, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        (by linarith [Real.two_le_pi,
          (div_le_one_of_le₀ (by linarith) (by positivity) : 1 / ((k : ℝ) + 1) ≤ 1)])
    have harg := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) hab
    rw [harg_inv a, harg_inv b, one_div, one_div, inv_inj] at harg
    exact_mod_cast add_right_cancel harg

/-- Infinite compact Hausdorff counterexample to Theorem 4.3 (iii) at `n = 1`: on
`G = Circle × DihedralGroup 4` and `H = (⊤ : Subgroup Circle).prod (Subgroup.zpowers (.r 1))`,
all standing hypotheses hold, yet `d^{(1)}(H, G) = 3 / 4 > 5 / 8`. -/
theorem circle_prod_dihedralFour_counterexample_thm43_iii :
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 4) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let H₂ : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.r 1)
    let H : Subgroup (Circle × DihedralGroup 4) := (⊤ : Subgroup Circle).prod H₂
    let K : Subgroup H := (Subgroup.center (Circle × DihedralGroup 4)).subgroupOf H
    Infinite (Circle × DihedralGroup 4) ∧
      ¬ IsMulCommutative (Circle × DihedralGroup 4) ∧
      H ≠ ⊤ ∧
      ∃ hH : IsClosed (H : Set (Circle × DihedralGroup 4)),
        ¬ H ≤ Subgroup.center (Circle × DihedralGroup 4) ∧
        Subgroup.upperCentralSeries (H ⧸ K) (1 - 1) ≠ ⊤ ∧
        relNilpotencyDegree 1 H hH = 3 / 4 ∧
        ((2 : ℝ) ^ (1 + 2) - 3) / (2 : ℝ) ^ (1 + 2) < relNilpotencyDegree 1 H hH := by
  intro _ _ _ H₂ H K
  have hH_cl : IsClosed (H : Set (Circle × DihedralGroup 4)) := by
    change IsClosed ((Set.univ : Set Circle) ×ˢ (H₂ : Set (DihedralGroup 4)))
    exact isClosed_univ.prod (isClosed_discrete _)
  have hbase := dihedralFour_zpowers_r_counterexample_thm43_iii
  dsimp only at hbase
  rcases hbase with ⟨hD4_nc, hH2_ne, hH2_cl, hH2_nZ, _, hd2, _⟩
  have : Infinite (Circle × DihedralGroup 4) := @Prod.infinite_of_left Circle _ infinite_circle _
  have hG_nc : ¬ IsMulCommutative (Circle × DihedralGroup 4) := fun _ ↦
    hD4_nc ⟨⟨fun a b ↦ (Prod.ext_iff.mp (mul_comm' ((1 : Circle), a) ((1 : Circle), b))).2⟩⟩
  have hH_ne : H ≠ ⊤ := fun htop ↦ hH2_ne <| eq_top_iff.mpr fun x _ ↦
    (htop ▸ Subgroup.mem_top ((1 : Circle), x)).2
  have hH_nZ : ¬ H ≤ Subgroup.center (Circle × DihedralGroup 4) := fun hle ↦ hH2_nZ fun x hx ↦
    Subgroup.mem_center_iff.mpr fun y ↦
      (Prod.ext_iff.mp (Subgroup.mem_center_iff.mp
        (hle (⟨trivial, hx⟩ : ((1 : Circle), x) ∈ H)) ((1 : Circle), y))).2
  have hK_ne : Subgroup.upperCentralSeries (H ⧸ K) (1 - 1) ≠ ⊤ :=
    upperCentralSeries_quotient_zero_ne_top H hH_nZ
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH_cl.isCompact
  let _ : CompactSpace H₂ := isCompact_iff_compactSpace.mp hH2_cl.isCompact
  let π : (H × (Circle × DihedralGroup 4)) →* (H₂ × DihedralGroup 4) :=
    { toFun := fun p ↦ (⟨(p.1 : Circle × DihedralGroup 4).2, p.1.2.2⟩, p.2.2)
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hπ_cont : Continuous π :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).subtype_mk _ |>.prodMk
      (continuous_snd.comp continuous_snd)
  have hπ_surj : Function.Surjective π := fun ⟨h, g⟩ ↦
    ⟨(⟨(1, (h : DihedralGroup 4)), trivial, h.2⟩, (1, g)), rfl⟩
  have hpre : relCommutingPairs H = π ⁻¹' relCommutingPairs H₂ := by
    ext ⟨⟨⟨c₁, h₁⟩, hh₁⟩, ⟨c₂, g₂⟩⟩
    simp only [Set.mem_preimage, mem_relCommutingPairs_iff]
    change ⁅(c₁, h₁), (c₂, g₂)⁆ = 1 ↔ ⁅h₁, g₂⁆ = 1
    rw [commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq_one_iff_mul_comm, Prod.ext_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mul_comm' c₁ c₂, h⟩⟩
  have hd : relNilpotencyDegree 1 H hH_cl = 3 / 4 := by
    rw [relNilpotencyDegree_one, relCommutativityDegree_def, hpre,
      borelHaar_real_preimage_of_surjective π hπ_cont hπ_surj (measurableSet_relCommutingPairs H₂),
      ← relCommutativityDegree_def H₂ hH2_cl, ← relNilpotencyDegree_one H₂ hH2_cl, hd2]
  refine ⟨inferInstance, hG_nc, hH_ne, hH_cl, hH_nZ, hK_ne, hd, ?_⟩
  rw [hd]; norm_num

/-- Intended-domain non-vacuity witness for Corollary 4.2 (and Corollary 4.1): the infinite
compact Hausdorff group `ℕ → DihedralGroup 3` is nontrivial with trivial center, and satisfies
`nilpotencyDegree n (ℕ → DihedralGroup 3) ≤ (2 ^ n - 1) / 2 ^ n` for every `1 ≤ n`. -/
theorem pi_nat_dihedralThree_cor42_witness (n : ℕ) (hn : 1 ≤ n) :
    let _ : TopologicalSpace (DihedralGroup 3) := ⊥
    let _ : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 3) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    Infinite (ℕ → DihedralGroup 3) ∧
      Nontrivial (ℕ → DihedralGroup 3) ∧
      Subgroup.center (ℕ → DihedralGroup 3) = ⊥ ∧
      nilpotencyDegree n (ℕ → DihedralGroup 3) ≤ ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  intro _ _ _
  have hZ : Subgroup.center (ℕ → DihedralGroup 3) = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    ext k
    have hfk : f k ∈ Subgroup.center (DihedralGroup 3) :=
      Subgroup.mem_center_iff.mpr fun g ↦ congrFun (Subgroup.mem_center_iff.mp hf (fun _ ↦ g)) k
    rw [dihedralThree_center_eq_bot, Subgroup.mem_bot] at hfk
    exact hfk
  have hinf : Infinite (ℕ → DihedralGroup 3) := Infinite.of_injective
    (fun k : ℕ ↦ Function.update (1 : ℕ → DihedralGroup 3) k (.r 1)) fun a b hab ↦ by
      by_contra hne
      have h := congrFun hab a
      simp only [Function.update_self, Function.update_of_ne hne, Pi.one_apply,
        DihedralGroup.one_def, DihedralGroup.r.injEq] at h
      exact absurd h (by decide)
  have hnt : Nontrivial (ℕ → DihedralGroup 3) := ⟨⟨1, fun _ ↦ .r 1, fun h ↦ by
    have := congrFun h 0
    simp only [Pi.one_apply, DihedralGroup.one_def, DihedralGroup.r.injEq] at this
    exact absurd this (by decide)⟩⟩
  exact ⟨hinf, hnt, hZ, nilpotencyDegree_le_of_nontrivial_of_center_eq_bot hZ hn⟩

/-- Intended-domain non-vacuity witness for Theorem 4.3 (iii): on the infinite nonabelian compact
Hausdorff group `G = Circle × (DihedralGroup 3 × DihedralGroup 3)` and the proper closed subgroup
`H = (⊥ : Subgroup Circle).prod ((⊤ : Subgroup (DihedralGroup 3)).prod ⊥)`, all repaired
hypotheses hold for every `1 ≤ n`, and
`relNilpotencyDegree n H hH ≤ (2 ^ (n + 2) - 3) / 2 ^ (n + 2)`. -/
theorem circle_prod_dihedralThree_thm43_iii_witness (n : ℕ) (hn : 1 ≤ n) :
    let _ : TopologicalSpace (DihedralGroup 3) := ⊥
    let _ : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 3) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let G := Circle × (DihedralGroup 3 × DihedralGroup 3)
    let H : Subgroup G :=
      (⊥ : Subgroup Circle).prod
        ((⊤ : Subgroup (DihedralGroup 3)).prod (⊥ : Subgroup (DihedralGroup 3)))
    Infinite G ∧
      ¬ IsMulCommutative G ∧
      H ≠ ⊤ ∧
      ∃ hH : IsClosed (H : Set G),
        ¬ H ≤ Subgroup.center G ∧
        ¬ Group.IsNilpotent (H ⧸ (Subgroup.center G).subgroupOf H) ∧
        relNilpotencyDegree n H hH ≤ ((2 : ℝ) ^ (n + 2) - 3) / (2 : ℝ) ^ (n + 2) := by
  intro _ _ _ G H
  have hH_cl : IsClosed (H : Set G) := by
    change IsClosed (({(1 : Circle)} : Set Circle) ×ˢ
      ((Set.univ : Set (DihedralGroup 3)) ×ˢ ({(1 : DihedralGroup 3)} : Set (DihedralGroup 3))))
    exact isClosed_singleton.prod (isClosed_univ.prod (isClosed_discrete _))
  have : Infinite G := @Prod.infinite_of_left Circle _ infinite_circle _
  have hD3_nc : ¬ IsMulCommutative (DihedralGroup 3) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hG_nc : ¬ IsMulCommutative G := fun _ ↦ hD3_nc ⟨⟨fun a b ↦
    (Prod.ext_iff.mp (Prod.ext_iff.mp (mul_comm' ((1 : Circle), (a, (1 : DihedralGroup 3)))
      ((1 : Circle), (b, (1 : DihedralGroup 3))))).2).1⟩⟩
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hmem : ((1 : Circle), ((1 : DihedralGroup 3), .r 1)) ∈ H := htop ▸ Subgroup.mem_top _
    have hbot : (.r (1 : ZMod 3) : DihedralGroup 3) = 1 := hmem.2.2
    exact absurd hbot (by decide)
  have hH_nZ : ¬ H ≤ Subgroup.center G := fun hle ↦ by
    have hmem : ((1 : Circle), (.r 1, (1 : DihedralGroup 3))) ∈ Subgroup.center G :=
      hle ⟨rfl, trivial, rfl⟩
    have hcomm := Subgroup.mem_center_iff.mp hmem ((1 : Circle), (.sr 0, (1 : DihedralGroup 3)))
    have hsr := (Prod.ext_iff.mp (Prod.ext_iff.mp hcomm).2).1
    simp only [Prod.snd_mul, Prod.fst_mul, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr.injEq] at hsr
    exact absurd hsr (by decide)
  have hnot_nil : ¬ Group.IsNilpotent (H ⧸ (Subgroup.center G).subgroupOf H) := by
    let e : DihedralGroup 3 ≃* (H ⧸ (Subgroup.center G).subgroupOf H) :=
      { toFun := fun x ↦ QuotientGroup.mk (⟨((1 : Circle), (x, (1 : DihedralGroup 3))),
          rfl, trivial, rfl⟩ : H)
        invFun := fun q ↦ Quotient.liftOn' q (fun h ↦ (h : G).2.1) fun a b hab ↦ by
          have hab' := QuotientGroup.leftRel_apply.mp hab
          change ((a⁻¹ * b : H) : G) ∈ Subgroup.center G at hab'
          have hmem : (a : G).2.1⁻¹ * (b : G).2.1 ∈ Subgroup.center (DihedralGroup 3) := by
            rw [Subgroup.mem_center_iff]
            intro d
            exact (Prod.ext_iff.mp (Prod.ext_iff.mp
              (Subgroup.mem_center_iff.mp hab' (1, (d, 1)))).2).1
          rw [dihedralThree_center_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
          exact hmem
        left_inv := fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn' q fun ⟨⟨c, d, e₁⟩, hc, _, he⟩ ↦ by
          have hc1 : c = 1 := hc
          have he1 : e₁ = 1 := he
          subst hc1; subst he1; rfl
        map_mul' := fun x y ↦ by
          change QuotientGroup.mk (⟨((1 : Circle), (x * y, (1 : DihedralGroup 3))),
              rfl, trivial, rfl⟩ : H) =
            QuotientGroup.mk ((⟨((1 : Circle), (x, (1 : DihedralGroup 3))),
              rfl, trivial, rfl⟩ : H) *
              (⟨((1 : Circle), (y, (1 : DihedralGroup 3))), rfl, trivial, rfl⟩ : H))
          congr 1
          exact Subtype.ext (Prod.ext (mul_one (1 : Circle)).symm
            (Prod.ext rfl (mul_one (1 : DihedralGroup 3)).symm)) }
    intro hnil
    have hnil_D3 : Group.IsNilpotent (DihedralGroup 3) :=
      (Group.isNilpotent_congr e).mpr hnil
    obtain ⟨k, hk⟩ := hnil_D3.nilpotent
    have hbot : Subgroup.upperCentralSeries (DihedralGroup 3) k = ⊥ :=
      upperCentralSeries_eq_bot_of_center_eq_bot (DihedralGroup 3) dihedralThree_center_eq_bot k
    rw [hbot] at hk
    exact absurd hk (by
      intro heq
      have hr : (.r (1 : ZMod 3) : DihedralGroup 3) ∈ (⊥ : Subgroup (DihedralGroup 3)) :=
        heq ▸ Subgroup.mem_top _
      rw [Subgroup.mem_bot] at hr
      exact absurd hr (by decide))
  exact ⟨inferInstance, hG_nc, hH_ne, hH_cl, hH_nZ, hnot_nil,
    relNilpotencyDegree_le_of_not_isNilpotent_quotient H hH_cl hn hnot_nil⟩

/-- Intended-domain non-vacuity witness for Theorem 4.3 (ii) (`n = 2`): on the infinite
nonabelian compact Hausdorff group `G = Circle × DihedralGroup 8`, the proper closed subgroup
`H = (⊤ : Subgroup Circle).prod (Subgroup.zpowers (.r 1))` satisfies `H ≰ Z_2(G)` while
`H / (Z(G) ∩ H)` is abelian (nilpotent of class at most `1`), and `d^{(2)}(H, G) = 1`. -/
theorem circle_prod_dihedralEight_thm43_ii_witness :
    let _ : TopologicalSpace (DihedralGroup 8) := ⊥
    let _ : DiscreteTopology (DihedralGroup 8) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 8) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let G := Circle × DihedralGroup 8
    let H : Subgroup G := (⊤ : Subgroup Circle).prod (Subgroup.zpowers (.r 1))
    Infinite G ∧
      ¬ IsMulCommutative G ∧
      H ≠ ⊤ ∧
      ∃ hH : IsClosed (H : Set G),
        ¬ H ≤ Subgroup.upperCentralSeries G 2 ∧
        Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (2 - 1) = ⊤ ∧
        relNilpotencyDegree 2 H hH = 1 := by
  intro _ _ _ G H
  have hH_cl : IsClosed (H : Set G) := by
    change IsClosed ((Set.univ : Set Circle) ×ˢ
      (Subgroup.zpowers (.r (1 : ZMod 8) : DihedralGroup 8) : Set (DihedralGroup 8)))
    exact isClosed_univ.prod (isClosed_discrete _)
  have : Infinite G := @Prod.infinite_of_left Circle _ infinite_circle _
  have hD8_nc : ¬ IsMulCommutative (DihedralGroup 8) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hG_nc : ¬ IsMulCommutative G := fun _ ↦
    hD8_nc ⟨⟨fun a b ↦ (Prod.ext_iff.mp (mul_comm' ((1 : Circle), a) ((1 : Circle), b))).2⟩⟩
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hmem : ((1 : Circle), (.sr 0 : DihedralGroup 8)) ∈ H := htop ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem.2
    have hneq : ((.r (1 : ZMod 8) : DihedralGroup 8) ^ k) ≠ .sr 0 := by
      rw [DihedralGroup.r_zpow]; simp
    exact hneq hk
  have hH_nZ2 : ¬ H ≤ Subgroup.upperCentralSeries G 2 := fun hle ↦ by
    have hr1 : ((1 : Circle), (.r 1 : DihedralGroup 8)) ∈ Subgroup.upperCentralSeries G 2 :=
      hle ⟨trivial, Subgroup.mem_zpowers _⟩
    have hc1 := (Subgroup.mem_upperCentralSeries_succ_iff).mp hr1
      ((1 : Circle), (.sr 0 : DihedralGroup 8))
    rw [Subgroup.upperCentralSeries_one] at hc1
    have hc2 := Subgroup.mem_center_iff.mp hc1 ((1 : Circle), (.sr 0 : DihedralGroup 8))
    have hsnd : (DihedralGroup.sr (0 : ZMod 8) : DihedralGroup 8) *
        ⁅DihedralGroup.r (1 : ZMod 8), DihedralGroup.sr 0⁆ =
        ⁅DihedralGroup.r (1 : ZMod 8), DihedralGroup.sr 0⁆ * DihedralGroup.sr 0 := by
      have := (Prod.ext_iff.mp hc2).2
      simpa [commutatorElement_def] using this
    exact absurd hsnd (by decide)
  have hH_comm : IsMulCommutative H := ⟨⟨fun ⟨⟨c₁, a₁⟩, _, ha₁⟩ ⟨⟨c₂, a₂⟩, _, ha₂⟩ ↦ by
    obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp ha₁
    obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp ha₂
    dsimp only at hk₁ hk₂
    apply Subtype.ext
    apply Prod.ext (mul_comm' c₁ c₂)
    change a₁ * a₂ = a₂ * a₁
    rw [← hk₁, ← hk₂, ← zpow_add, add_comm, zpow_add]⟩⟩
  have hQ_comm : IsMulCommutative (H ⧸ (Subgroup.center G).subgroupOf H) :=
    ⟨⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ by
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [@mul_comm' H _ hH_comm x y]⟩⟩
  have hquot : Subgroup.upperCentralSeries (H ⧸ (Subgroup.center G).subgroupOf H) (2 - 1) = ⊤ :=
    Subgroup.upperCentralSeries_one_eq_top_iff.mpr hQ_comm
  exact ⟨inferInstance, hG_nc, hH_ne, hH_cl, hH_nZ2, hquot,
    relNilpotencyDegree_eq_one_of_quotient_upperCentralSeries_eq_top H hH_cl (by decide) hquot⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_0910_4716
