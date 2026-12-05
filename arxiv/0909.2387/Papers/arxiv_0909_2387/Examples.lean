module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Juan Li, "On the
   transcendence of some infinite sums", arXiv:0909.2387, https://arxiv.org/abs/0909.2387, DOI:
   https://doi.org/10.1112/jlms/jdp029. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.PeriodicSum.RationalSeries
public import Papers.arxiv_0909_2387.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 1 Examples and Scalar-Multiple Counterexample

Formalization of the introductory examples in Section 1 of Pingzhi Yuan and Juan Li's paper
*On the transcendence of some infinite sums* (`arXiv:0909.2387`), together with a compiling
counterexample demonstrating the necessity of the nonzero scalar factor in the exceptional
families of Theorem 1.1 and Proposition 3.2:

- `example_deg3_pos` and `example_deg3_transcendental`: positivity and transcendence of
  `∑' n, 1 / ((3n + 1)(3n + 2)(3n + 3))`.
- `example_lehmer_eq_pi_div_three` and `example_lehmer_transcendental`: Lehmer's (1975) identity
  `∑' n, 1 / ((n + 1)(2n + 1)(4n + 1)) = π / 3` and its transcendence.
- `example_tijdeman_reduction_eq_sub_linear` and `example_tijdeman_reduction_eq_deg2`: Tijdeman's
  reduction identities for `∑' n, 1 / ((2n + 1)(2n + 2)(2n + 3))`.
- `counterexample_scaled_q4_not_transcendental`: explicit verification that scaling the
  canonical `q = 4` exceptional numerator by `2` satisfies every hypothesis of Theorem 1.1 and
  Proposition 3.2 while summing to `0` (hence not transcendental) and differing from the two
  unscaled canonical numerators.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0909_2387

open Filter Polynomial PaperLib
open scoped Topology

/-! ### Auxiliary Lemmas for Cyclotomic Irreducibility and Elementary Series -/

private lemma natCast_mem_bot (k : ℕ) : (k : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  simpa only [map_natCast] using (⊥ : IntermediateField ℚ ℂ).algebraMap_mem (k : ℚ)

private lemma irreducible_cyclotomic_bot {q : ℕ} (hq : 0 < q) :
    Irreducible (Polynomial.cyclotomic q (⊥ : IntermediateField ℚ ℂ)) := by
  have hrat : Irreducible (Polynomial.cyclotomic q ℚ) := Polynomial.cyclotomic.irreducible_rat hq
  let e : ℚ ≃+* (⊥ : IntermediateField ℚ ℂ) := (IntermediateField.botEquiv ℚ ℂ).symm.toRingEquiv
  have heq_symm : (Polynomial.cyclotomic q (⊥ : IntermediateField ℚ ℂ)).map e.symm.toRingHom =
      Polynomial.cyclotomic q ℚ :=
    Polynomial.map_cyclotomic q e.symm.toRingHom
  have hback : ∀ p : Polynomial (⊥ : IntermediateField ℚ ℂ),
      (p.map e.symm.toRingHom).map e.toRingHom = p := fun p ↦ by
    rw [Polynomial.map_map]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := by ext x; simp
    rw [hcomp, Polynomial.map_id]
  refine ⟨fun hu ↦ hrat.not_isUnit (heq_symm ▸ hu.map (Polynomial.mapRingHom e.symm.toRingHom)),
    fun a b hab ↦ ?_⟩
  have hmul : Polynomial.cyclotomic q ℚ = a.map e.symm.toRingHom * b.map e.symm.toRingHom := by
    rw [← Polynomial.map_mul, ← hab, heq_symm]
  exact (hrat.isUnit_or_isUnit hmul).imp
    (fun hu ↦ hback a ▸ hu.map (Polynomial.mapRingHom e.toRingHom))
    (fun hu ↦ hback b ▸ hu.map (Polynomial.mapRingHom e.toRingHom))

private lemma irreducible_cyclotomic_adjoin_of_le_bot {q : ℕ} (hq : 0 < q) {S : Set ℂ}
    (hS : ∀ x ∈ S, x ∈ (⊥ : IntermediateField ℚ ℂ)) :
    Irreducible (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ S)) :=
  irreducible_cyclotomic_of_le
    (IntermediateField.adjoin_le_iff.mpr hS) (irreducible_cyclotomic_bot hq)

private lemma sum_range_two_mul_leibniz (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) =
      ∑ m ∈ Finset.range N, ((4 * (m : ℝ) + 1)⁻¹ - (4 * (m : ℝ) + 3)⁻¹) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have heven : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, heven]; ring
    rw [heven, hodd]
    push_cast
    ring_nf

private lemma tsum_inv_four_add_one_sub_three_real :
    (∑' n : ℕ, ((4 * (n : ℝ) + 1)⁻¹ - (4 * (n : ℝ) + 3)⁻¹)) = Real.pi / 4 := by
  have hsumC : Summable (fun n : ℕ ↦
      ((4 : ℂ) * (n : ℂ) + 1)⁻¹ - ((4 : ℂ) * (n : ℂ) + 3)⁻¹) := by
    simpa using NumberTheory.summable_inv_linear_sub_inv_linear (q := 4) (by norm_num) 1 3
  have hsumR : Summable (fun n : ℕ ↦ (4 * (n : ℝ) + 1)⁻¹ - (4 * (n : ℝ) + 3)⁻¹) := by
    refine Complex.summable_ofReal.mp ?_
    convert hsumC using 1
    ext n; push_cast; rfl
  have hlim₁ := hsumR.hasSum.tendsto_sum_nat
  have htwo : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim₂ : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((4 * (m : ℝ) + 1)⁻¹ - (4 * (m : ℝ) + 3)⁻¹))
      atTop (𝓝 (Real.pi / 4)) := by
    have hcomp := Real.tendsto_sum_pi_div_four.comp htwo
    exact hcomp.congr fun N ↦ sum_range_two_mul_leibniz N
  exact tendsto_nhds_unique hlim₁ hlim₂

private lemma tsum_inv_four_add_one_sub_three_complex :
    (∑' n : ℕ, (((4 : ℂ) * (n : ℂ) + 1)⁻¹ - ((4 : ℂ) * (n : ℂ) + 3)⁻¹)) = (Real.pi : ℂ) / 4 := by
  have hcast : (∑' n : ℕ, (((4 : ℂ) * (n : ℂ) + 1)⁻¹ - ((4 : ℂ) * (n : ℂ) + 3)⁻¹)) =
      (((∑' n : ℕ, ((4 * (n : ℝ) + 1)⁻¹ - (4 * (n : ℝ) + 3)⁻¹)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hcast, tsum_inv_four_add_one_sub_three_real]
  push_cast; rfl

private lemma tsum_inv_two_add_three_sub_one_real :
    (∑' n : ℕ, ((2 * (n : ℝ) + 3)⁻¹ - (2 * (n : ℝ) + 1)⁻¹)) = -1 := by
  have hsumC : Summable (fun n : ℕ ↦
      ((2 : ℂ) * (n : ℂ) + 3)⁻¹ - ((2 : ℂ) * (n : ℂ) + 1)⁻¹) := by
    simpa using NumberTheory.summable_inv_linear_sub_inv_linear (q := 2) (by norm_num) 3 1
  have hsumR : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 3)⁻¹ - (2 * (n : ℝ) + 1)⁻¹) := by
    refine Complex.summable_ofReal.mp ?_
    convert hsumC using 1
    ext n; push_cast; rfl
  have hlim₁ := hsumR.hasSum.tendsto_sum_nat
  have hden : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hlim₂ : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((2 * (m : ℝ) + 3)⁻¹ - (2 * (m : ℝ) + 1)⁻¹))
      atTop (𝓝 (-1 : ℝ)) := by
    have ht : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ - 1) atTop (𝓝 (-1 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp hden).sub tendsto_const_nhds
    refine ht.congr fun N ↦ ?_
    have htel := Finset.sum_range_sub (fun m : ℕ ↦ (2 * (m : ℝ) + 1)⁻¹) N
    rw [show (2 * ((0 : ℕ) : ℝ) + 1)⁻¹ = (1 : ℝ) by norm_num] at htel
    rw [← htel]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring_nf
  exact tendsto_nhds_unique hlim₁ hlim₂

private lemma tsum_inv_two_add_three_sub_one_complex :
    (∑' n : ℕ, (((2 : ℂ) * (n : ℂ) + 3)⁻¹ - ((2 : ℂ) * (n : ℂ) + 1)⁻¹)) = -1 := by
  have hcast : (∑' n : ℕ, (((2 : ℂ) * (n : ℂ) + 3)⁻¹ - ((2 : ℂ) * (n : ℂ) + 1)⁻¹)) =
      (((∑' n : ℕ, ((2 * (n : ℝ) + 3)⁻¹ - (2 * (n : ℝ) + 1)⁻¹)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hcast, tsum_inv_two_add_three_sub_one_real]
  push_cast; rfl

/-! ### Section 1 Examples -/

/-- Positivity of the introductory degree-three rational series
`∑' n, 1 / ((3n + 1)(3n + 2)(3n + 3))`. -/
theorem example_deg3_pos :
    0 < ∑' n : ℕ, (1 : ℝ) / ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 3)) := by
  have hsumC : Summable (fun n : ℕ ↦
      (1 : ℂ) / ((3 * (n : ℂ) + 1) * (3 * (n : ℂ) + 2) * (3 * (n : ℂ) + 3))) := by
    convert summable_generalRatSum (P := 1) (q := 3) (by norm_num) (![1, 2, 3] : Fin 3 → ℕ)
      (Or.inr ⟨by norm_num, by simp⟩) using 1
    ext n; simp [Fin.prod_univ_three]
  have hsumR : Summable (fun n : ℕ ↦
      (1 : ℝ) / ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 3))) := by
    refine Complex.summable_ofReal.mp ?_
    convert hsumC using 1
    ext n; push_cast; rfl
  exact hsumR.tsum_pos (fun n ↦ by positivity) 0 (by positivity)

/-- Transcendence of the introductory degree-three rational series
`∑' n, 1 / ((3n + 1)(3n + 2)(3n + 3))`. -/
theorem example_deg3_transcendental :
    Transcendental ℚ
      (∑' n : ℕ, (1 : ℂ) / ((3 * (n : ℂ) + 1) * (3 * (n : ℂ) + 2) * (3 * (n : ℂ) + 3))) := by
  have hrew : (∑' n : ℕ,
      (1 : ℂ) / ((3 * (n : ℂ) + 1) * (3 * (n : ℂ) + 2) * (3 * (n : ℂ) + 3))) =
      ∑' n : ℕ, ((0 : ℂ) * (n : ℂ) + 1) /
        ∏ i : Fin 3, ((3 : ℂ) * (n : ℂ) + ((![1, 2, 3] : Fin 3 → ℤ) i : ℂ)) :=
    tsum_congr fun n ↦ by simp [Fin.prod_univ_three]
  rw [hrew]
  refine NumberTheory.transcendental_tsum_degThree (q := 3) (by norm_num)
    (Or.inr one_ne_zero) isAlgebraic_zero isAlgebraic_one ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine irreducible_cyclotomic_adjoin_of_le_bot (by norm_num) ?_
    rintro x (rfl | rfl)
    · exact (⊥ : IntermediateField ℚ ℂ).zero_mem
    · exact (⊥ : IntermediateField ℚ ℂ).one_mem
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro n i; fin_cases i <;> simp <;> omega
  · decide
  · norm_num
  · norm_num
  · norm_num

/-- Lehmer's identity (1975): `∑' n, 1 / ((n + 1)(2n + 1)(4n + 1)) = π / 3`. -/
theorem example_lehmer_eq_pi_div_three :
    (∑' n : ℕ, (1 : ℂ) / (((n : ℂ) + 1) * (2 * (n : ℂ) + 1) * (4 * (n : ℂ) + 1))) =
      (Real.pi : ℂ) / 3 := by
  have hpt : ∀ n : ℕ,
      (1 : ℂ) / (((n : ℂ) + 1) * (2 * (n : ℂ) + 1) * (4 * (n : ℂ) + 1)) =
        (4 / 3 : ℂ) * (((4 : ℂ) * (n : ℂ) + 1)⁻¹ - ((4 : ℂ) * (n : ℂ) + 3)⁻¹) -
        (8 / 3 : ℂ) * ((16 * (n : ℂ) ^ 2 + 12 * (n : ℂ) + (-1)) /
          ∏ i : Fin 4, ((4 : ℂ) * (n : ℂ) + ((![1, 2, 3, 4] : Fin 4 → ℕ) i : ℂ))) := by
    intro n
    have hprod : ∏ i : Fin 4, ((4 : ℂ) * (n : ℂ) + ((![1, 2, 3, 4] : Fin 4 → ℕ) i : ℂ)) =
        (4 * (n : ℂ) + 1) * (4 * (n : ℂ) + 2) * (4 * (n : ℂ) + 3) * (4 * (n : ℂ) + 4) := by
      simp [Fin.prod_univ_four]
    have hR : (1 : ℝ) / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1)) =
        (4 / 3 : ℝ) * (((4 : ℝ) * (n : ℝ) + 1)⁻¹ - ((4 : ℝ) * (n : ℝ) + 3)⁻¹) -
        (8 / 3 : ℝ) * ((16 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + (-1)) /
          ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 4))) := by
      field_simp
      ring
    rw [hprod]
    have hC := congrArg Complex.ofReal hR
    push_cast at hC
    exact hC
  have hs1 : Summable (fun n : ℕ ↦
      (4 / 3 : ℂ) * (((4 : ℂ) * (n : ℂ) + 1)⁻¹ - ((4 : ℂ) * (n : ℂ) + 3)⁻¹)) := by
    simpa using
      (NumberTheory.summable_inv_linear_sub_inv_linear (q := 4) (by norm_num) 1 3).mul_left
        (4 / 3 : ℂ)
  have hs2 : Summable (fun n : ℕ ↦
      (8 / 3 : ℂ) * ((16 * (n : ℂ) ^ 2 + 12 * (n : ℂ) + (-1)) /
        ∏ i : Fin 4, ((4 : ℂ) * (n : ℂ) + ((![1, 2, 3, 4] : Fin 4 → ℕ) i : ℂ)))) :=
    (summable_deg4Series 16 12 (-1) (by norm_num) ![1, 2, 3, 4]).mul_left (8 / 3 : ℂ)
  have hdeg4 : (∑' n : ℕ, (16 * (n : ℂ) ^ 2 + 12 * (n : ℂ) + (-1)) /
      ∏ i : Fin 4, ((4 : ℂ) * (n : ℂ) + ((![1, 2, 3, 4] : Fin 4 → ℕ) i : ℂ))) =
      deg4Series 16 12 (-1) 4 ![1, 2, 3, 4] := by
    simp [deg4Series_def]
  rw [tsum_congr hpt, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
    tsum_inv_four_add_one_sub_three_complex, hdeg4, canonicalDeg4Q4Series_eq_zero]
  ring

/-- Transcendence of Lehmer's series `∑' n, 1 / ((n + 1)(2n + 1)(4n + 1))`. -/
theorem example_lehmer_transcendental :
    Transcendental ℚ
      (∑' n : ℕ, (1 : ℂ) / (((n : ℂ) + 1) * (2 * (n : ℂ) + 1) * (4 * (n : ℂ) + 1))) := by
  have hrew : (∑' n : ℕ,
      (1 : ℂ) / (((n : ℂ) + 1) * (2 * (n : ℂ) + 1) * (4 * (n : ℂ) + 1))) =
      ∑' n : ℕ, ((0 : ℂ) * (n : ℂ) + 8) /
        ∏ i : Fin 3, ((4 : ℂ) * (n : ℂ) + ((![1, 2, 4] : Fin 3 → ℤ) i : ℂ)) := by
    refine tsum_congr fun n ↦ ?_
    have hprod : ∏ i : Fin 3, ((4 : ℂ) * (n : ℂ) + ((![1, 2, 4] : Fin 3 → ℤ) i : ℂ)) =
        (4 * (n : ℂ) + 1) * (4 * (n : ℂ) + 2) * (4 * (n : ℂ) + 4) := by
      simp [Fin.prod_univ_three]
    have hR : (1 : ℝ) / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1)) =
        ((0 : ℝ) * (n : ℝ) + 8) /
          ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 4)) := by
      field_simp
      ring
    rw [hprod]
    have hC := congrArg Complex.ofReal hR
    push_cast at hC
    exact hC
  rw [hrew]
  refine NumberTheory.transcendental_tsum_degThree (q := 4) (by norm_num)
    (Or.inr (by norm_num)) isAlgebraic_zero (isAlgebraic_natCast 8) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine irreducible_cyclotomic_adjoin_of_le_bot (by norm_num) ?_
    rintro x (rfl | rfl)
    · exact (⊥ : IntermediateField ℚ ℂ).zero_mem
    · exact natCast_mem_bot 8
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro n i; fin_cases i <;> simp <;> omega
  · decide
  · norm_num
  · norm_num
  · norm_num

/-- Tijdeman's reduction identity expressing `∑' n, 1 / ((2n + 1)(2n + 2)(2n + 3))` in terms of
differences of reciprocals of linear forms. -/
theorem example_tijdeman_reduction_eq_sub_linear :
    (∑' n : ℕ, (1 : ℂ) / ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 3))) =
      -1 / 2 + ∑' n : ℕ, (1 / (2 * (n : ℂ) + 1) - 1 / (2 * (n : ℂ) + 2)) := by
  have hpt : ∀ n : ℕ,
      (1 : ℂ) / ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 3)) =
        (1 / 2 : ℂ) * (((2 : ℂ) * (n : ℂ) + 3)⁻¹ - ((2 : ℂ) * (n : ℂ) + 1)⁻¹) +
        (1 / (2 * (n : ℂ) + 1) - 1 / (2 * (n : ℂ) + 2)) := by
    intro n
    have h1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
    have h2 : 2 * (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show 2 * n + 2 ≠ 0 by omega)
    have h3 : 2 * (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (show 2 * n + 3 ≠ 0 by omega)
    field_simp [h1, h2, h3]
    ring
  have hs1 : Summable (fun n : ℕ ↦
      (1 / 2 : ℂ) * (((2 : ℂ) * (n : ℂ) + 3)⁻¹ - ((2 : ℂ) * (n : ℂ) + 1)⁻¹)) := by
    simpa using
      (NumberTheory.summable_inv_linear_sub_inv_linear (q := 2) (by norm_num) 3 1).mul_left
        (1 / 2 : ℂ)
  have hs2 : Summable (fun n : ℕ ↦ 1 / (2 * (n : ℂ) + 1) - 1 / (2 * (n : ℂ) + 2)) := by
    simpa [one_div] using
      NumberTheory.summable_inv_linear_sub_inv_linear (q := 2) (by norm_num) 1 2
  rw [tsum_congr hpt, hs1.tsum_add hs2, tsum_mul_left, tsum_inv_two_add_three_sub_one_complex]
  ring

/-- Tijdeman's reduction identity expressing `∑' n, 1 / ((2n + 1)(2n + 2)(2n + 3))` in terms of a
degree-two rational series. -/
theorem example_tijdeman_reduction_eq_deg2 :
    (∑' n : ℕ, (1 : ℂ) / ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 3))) =
      -1 / 2 + ∑' n : ℕ, (1 : ℂ) / ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2)) := by
  rw [example_tijdeman_reduction_eq_sub_linear]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have h1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  have h2 : 2 * (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show 2 * n + 2 ≠ 0 by omega)
  field_simp [h1, h2]
  ring

/-! ### Counterexample for Omitted Nonzero Scalar Factor in Exceptional Cases -/

private lemma fin4_erase_eq_filter_ex (k : Fin 4) :
    Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by ext j; simp [ne_comm]

/-- Counterexample to the literal unscaled statements of Theorem 1.1 and Proposition 3.2:
for `(α, β, γ) = (32, 24, -2)`, `q = 4`, and `s = ![1, 2, 3, 4]`, every hypothesis of Theorem 1.1
and Proposition 3.2 holds, yet the series sums to `0` (hence is algebraic rather than
transcendental), its numerator polynomial differs from both unscaled canonical exceptional
numerators `16X^2 + 12X - 1` and `36X^2 + 36X - 1`, and it belongs to the corrected scaled
exceptional predicate `IsDeg4Exceptional`. -/
theorem counterexample_scaled_q4_not_transcendental :
    IsAlgebraic ℚ (32 : ℂ) ∧ IsAlgebraic ℚ (24 : ℂ) ∧ IsAlgebraic ℚ (-2 : ℂ) ∧
      Function.Injective (![1, 2, 3, 4] : Fin 4 → ℕ) ∧
      (∀ i, 1 ≤ (![1, 2, 3, 4] : Fin 4 → ℕ) i ∧ (![1, 2, 3, 4] : Fin 4 → ℕ) i ≤ 4) ∧
      IsCoprime (deg4NumPoly 32 24 (-2))
        (∏ i : Fin 4,
          (Polynomial.C (4 : ℂ) * Polynomial.X +
            Polynomial.C ((![1, 2, 3, 4] : Fin 4 → ℕ) i : ℂ))) ∧
      (Finset.univ.gcd (![1, 2, 3, 4] : Fin 4 → ℕ)).Coprime 4 ∧
      Irreducible (Polynomial.cyclotomic 4
        (IntermediateField.adjoin ℚ ({(32 : ℂ), 24, -2} : Set ℂ))) ∧
      coprimeCount 4 ![1, 2, 3, 4] = 2 ∧
      deg4Series 32 24 (-2) 4 ![1, 2, 3, 4] = 0 ∧
      ¬ Transcendental ℚ (deg4Series 32 24 (-2) 4 ![1, 2, 3, 4]) ∧
      deg4NumPoly 32 24 (-2) ≠ deg4NumPoly 16 12 (-1) ∧
      deg4NumPoly 32 24 (-2) ≠ deg4NumPoly 36 36 (-1) ∧
      IsDeg4Exceptional 32 24 (-2) 4 ![1, 2, 3, 4] := by
  let s : Fin 4 → ℕ := ![1, 2, 3, 4]
  have hs_inj : Function.Injective s := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [s]
  have hs_range : ∀ i : Fin 4, 1 ≤ s i ∧ s i ≤ 4 := fun i ↦ by fin_cases i <;> decide
  have hcop : IsCoprime (deg4NumPoly 32 24 (-2))
      (∏ i : Fin 4, (Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C (s i : ℂ))) := by
    have hsZ : Function.Injective (fun i : Fin 4 ↦ (s i : ℤ)) :=
      fun _ _ hab ↦ hs_inj (Int.ofNat.inj hab)
    have hiff :=
      (NumberTheory.isCoprime_prod_iff_forall_lagrangePartialFractionCoeff_ne_zero
        (q := 4) (by norm_num) hsZ (deg4NumPoly 32 24 (-2))).mpr
    simpa only [Int.cast_natCast, Nat.cast_ofNat] using hiff fun i ↦ by
      fin_cases i <;> simp [s, NumberTheory.lagrangePartialFractionCoeff_def,
        fin4_erase_eq_filter_ex, Finset.prod_filter, Fin.prod_univ_four] <;> norm_num
  have hgcd : (Finset.univ.gcd s).Coprime 4 := by
    rw [gcd_finset_coprime_iff]
    intro p hp _
    exact ⟨0, by simpa [s] using hp.not_dvd_one⟩
  have hirr : Irreducible (Polynomial.cyclotomic 4
      (IntermediateField.adjoin ℚ ({(32 : ℂ), 24, -2} : Set ℂ))) := by
    refine irreducible_cyclotomic_adjoin_of_le_bot (by norm_num) ?_
    rintro x (rfl | rfl | rfl)
    · exact natCast_mem_bot 32
    · exact natCast_mem_bot 24
    · exact (⊥ : IntermediateField ℚ ℂ).neg_mem (natCast_mem_bot 2)
  have hrho : coprimeCount 4 s = 2 := by
    rw [coprimeCount_def]
    decide
  have hex : IsDeg4Exceptional 32 24 (-2) 4 s := by
    rw [isDeg4Exceptional_iff]
    refine Or.inl ⟨rfl, ?_, 2, by norm_num, ?_⟩
    · ext x; simp [s]; tauto
    · rw [deg4NumPoly_C_mul, deg4NumPoly_eq_iff]; norm_num
  have hzero : deg4Series 32 24 (-2) 4 s = 0 := deg4Series_eq_zero_of_isDeg4Exceptional hex
  refine ⟨isAlgebraic_natCast 32, isAlgebraic_natCast 24, (isAlgebraic_natCast 2).neg,
    hs_inj, hs_range, hcop, hgcd, hirr, hrho, hzero, ?_, ?_, ?_, hex⟩
  · rw [hzero]; exact fun h ↦ h isAlgebraic_zero
  · rw [ne_eq, deg4NumPoly_eq_iff]; norm_num
  · rw [ne_eq, deg4NumPoly_eq_iff]; norm_num

end Papers.arxiv_0909_2387
