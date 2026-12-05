module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Maximum Entropy on
   Compact Groups", arXiv:0901.0015 (2009-03-29 revision), https://arxiv.org/abs/0901.0015, DOI:
   https://doi.org/10.3390/e11020222. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0901_0015.ConvolutionConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Right-Convolution Counterexample for Corollary 20 (Section 5)

This module isolates the counterexample to the right-convolution inequality
`d(P^{*n} ∗ P_β, P^{*n}) ≤ d(P_β, δ_1)` written in the proof of Corollary 20
(`compgr6.tex:795-798`) of Peter Harremoës, "Maximum Entropy on Compact Groups"
(`arXiv:0901.0015`, staged 2009-03-29 revision). On the non-abelian symmetric group
`Equiv.Perm (Fin 3)` with a right-invariant continuous distortion, right convolution fails, whereas
the corrected left placement `d(P_β ∗ Q, Q) ≤ gibbsDistortion d β` is proved in
`ConvolutionConvergence.lean` (`distortionOT_mconv_left_le_gibbsDistortion`).

## Main declarations

- `dweakkonv_right_mconv_counterexample`: refutes the universal right-convolution bound for
  right-invariant continuous distortions on `Equiv.Perm (Fin 3)`.

## Source correspondence

- `compgr6.tex:795-798` (Corollary 20): `dweakkonv_right_mconv_counterexample`.

## Formalization notes

- `compgr6.tex:795-798` places `P_β` on the right of `P^{*n}`, which fails for non-abelian
  compact groups under a right-invariant distortion (`dweakkonv_right_mconv_counterexample`);
  placing `P_β` on the left holds in general (`distortionOT_mconv_left_le_gibbsDistortion`).
-/

public section

namespace Papers.arxiv_0901_0015

open InformationTheory MeasureTheory Set
open scoped ENNReal NNReal

section DWeakKonvErratum

private lemma s3_card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private lemma s3_tau0_ne_one : Equiv.swap (0 : Fin 3) 1 ≠ 1 := fun h ↦ by
  have := Equiv.congr_fun h 0
  revert this
  decide

private lemma s3_tau1_ne_one : Equiv.swap (1 : Fin 3) 2 ≠ 1 := fun h ↦ by
  have := Equiv.congr_fun h 1
  revert this
  decide

private lemma s3_tau1_ne_tau0 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 := fun h ↦ by
  have := Equiv.congr_fun h 0
  revert this
  decide

private lemma s3_tau1_mul_tau1 :
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 = 1 :=
  Equiv.swap_mul_self _ _

private lemma s3_conj_ne_one :
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠ 1 :=
  fun h ↦ by
    have := Equiv.congr_fun h 0
    revert this
    decide

private lemma s3_conj_ne_tau0 :
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (0 : Fin 3) 1 := fun h ↦ by
  have := Equiv.congr_fun h 2
  revert this
  decide

private lemma s3_erase_card :
    ((Finset.univ.erase (1 : Equiv.Perm (Fin 3))).erase (Equiv.swap 0 1)).card = 4 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨s3_tau0_ne_one, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, s3_card]

private lemma s3_eq_of_vals {g p : Equiv.Perm (Fin 3)}
    (h0 : g 0 = p 0) (h1 : g 1 = p 1) (h2 : g 2 = p 2) : g = p :=
  Equiv.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma s3_generated_exhaustive (g : Equiv.Perm (Fin 3)) :
    g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
      g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      g = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  have hne : ∀ {a b : Fin 3}, a ≠ b → g a ≠ g b := fun hab h ↦ hab (g.injective h)
  generalize h0 : g 0 = a
  generalize h1 : g 1 = b
  generalize h2 : g 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (first
      | exact absurd (h0.trans h1.symm) (hne (by decide))
      | exact absurd (h0.trans h2.symm) (hne (by decide))
      | exact absurd (h1.trans h2.symm) (hne (by decide))
      | exact Or.inl (s3_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide))
          (h2.trans (by decide)))
      | exact Or.inr (Or.inl (s3_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide))
          (h2.trans (by decide))))
      | exact Or.inr (Or.inr (Or.inl (s3_eq_of_vals (h0.trans (by decide))
          (h1.trans (by decide)) (h2.trans (by decide)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (s3_eq_of_vals (h0.trans (by decide))
          (h1.trans (by decide)) (h2.trans (by decide))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (s3_eq_of_vals (h0.trans (by decide))
          (h1.trans (by decide)) (h2.trans (by decide)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (s3_eq_of_vals (h0.trans (by decide))
          (h1.trans (by decide)) (h2.trans (by decide))))))))

private lemma s3_subgroup_top (F : Subgroup (Equiv.Perm (Fin 3)))
    (h0 : Equiv.swap (0 : Fin 3) 1 ∈ F) (h1 : Equiv.swap (1 : Fin 3) 2 ∈ F) : F = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases s3_generated_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact F.one_mem
  · exact h0
  · exact h1
  · exact F.mul_mem h0 h1
  · exact F.mul_mem h1 h0
  · exact F.mul_mem (F.mul_mem h0 h1) h0

/-- **Counterexample for the right-convolution proof step in Corollary 20 (`compgr6.tex:795-798`)**:
the right-convolution bound `d(P^{*n} ∗ P_β, P^{*n}) ≤ d(P_β, δ_1)` written in the proof of
Corollary 20 fails for right-invariant distortions on non-abelian compact groups
(`Equiv.Perm (Fin 3)`), even when `P` has non-coset support and `D(P ‖ U) < ∞`. Placing
`P_β` on the left (`distortionOT_mconv_left_le_gibbsDistortion`) holds in general. -/
theorem dweakkonv_right_mconv_counterexample :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] (d : G × G → ℝ)
        (hd : IsContinuousDistortion d), IsRightInvariantDistortion d →
        ∀ (P : Measure G) [IsProbabilityMeasure P] [P.Regular],
          HasNonCosetSupport P → klDiv P (Measure.haarProbMeasure G) ≠ ⊤ →
            ∀ (β : ℝ) (n : ℕ),
              have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
              have : IsProbabilityMeasure (gibbsMeasure d β) :=
                isProbabilityMeasure_gibbsMeasure hd β
              distortionOT d ⟨mconvPow P n ∗ₘ gibbsMeasure d β, inferInstance⟩
                  ⟨mconvPow P n, inferInstance⟩ ≤
                distortionOT d ⟨gibbsMeasure d β, inferInstance⟩
                  ⟨Measure.dirac 1, inferInstance⟩ := by
  classical
  intro hfor
  let G := Equiv.Perm (Fin 3)
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  let _ : BorelSpace G :=
    ⟨le_antisymm (fun s _ ↦ @MeasurableSpace.measurableSet_generateFrom G
      {U | IsOpen U} s (isOpen_discrete s)) le_top⟩
  let τ₀ : G := Equiv.swap 0 1
  let τ₁ : G := Equiv.swap 1 2
  have hτ₀_ne1 : τ₀ ≠ 1 := s3_tau0_ne_one
  have hτ₁_ne1 : τ₁ ≠ 1 := s3_tau1_ne_one
  have hτ₁_ne0 : τ₁ ≠ τ₀ := s3_tau1_ne_tau0
  have hconj_ne1 : τ₁ * τ₀ * τ₁ ≠ 1 := s3_conj_ne_one
  have hconj_ne0 : τ₁ * τ₀ * τ₁ ≠ τ₀ := s3_conj_ne_tau0
  let φ : G → ℝ := fun g ↦ if g = 1 then 0 else if g = τ₀ then 1 else 10
  let d : G × G → ℝ := fun p ↦ φ (p.1 * p.2⁻¹)
  have hd : IsContinuousDistortion d := by
    refine isContinuousDistortion_of_mul_inv continuous_of_discreteTopology (fun g ↦ ?_)
      (fun g ↦ ?_)
    · dsimp only [φ]; split_ifs <;> norm_num
    · constructor
      · intro h
        dsimp only [φ] at h
        by_cases h1 : g = 1
        · exact h1
        · by_cases h2 : g = τ₀ <;> simp [h1, h2, hτ₀_ne1] at h
      · rintro rfl; simp [φ]
  have hr : IsRightInvariantDistortion d := isRightInvariantDistortion_of_mul_inv φ
  let w1 : ℝ≥0 := 1 / 100
  let w2 : ℝ≥0 := 98 / 100
  let P : Measure G :=
    (w1 : ℝ≥0∞) • Measure.dirac 1 + (w1 : ℝ≥0∞) • Measure.dirac τ₀ +
      (w2 : ℝ≥0∞) • Measure.dirac τ₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add,
      show w1 + w1 + w2 = 1 by norm_num [w1, w2], ENNReal.coe_one]⟩
  have hP_reg : P.Regular := inferInstance
  have hP_supp_mem : ∀ {x : G}, 0 < P {x} → x ∈ P.support := fun {x} hx ↦
    (Measure.mem_support_iff_forall x).mpr fun U hU ↦
      hx.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  have hsupp : HasNonCosetSupport P := by
    rw [hasNonCosetSupport_iff]
    intro F g hF hsub
    have h1_supp : (1 : G) ∈ P.support := hP_supp_mem (by
      simp only [P, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton (1 : G))]
      positivity)
    have h0_supp : τ₀ ∈ P.support := hP_supp_mem (by
      have : (w1 : ℝ≥0∞) * Measure.dirac τ₀ {τ₀} ≤ P {τ₀} := by
        calc (w1 : ℝ≥0∞) * Measure.dirac τ₀ {τ₀}
            ≤ (w1 : ℝ≥0∞) * Measure.dirac 1 {τ₀} + (w1 : ℝ≥0∞) * Measure.dirac τ₀ {τ₀} :=
              le_add_self
          _ ≤ _ := le_self_add
      simp only [Measure.dirac_apply_of_mem (Set.mem_singleton τ₀), mul_one] at this
      exact (ENNReal.coe_pos.mpr (by norm_num [w1])).trans_le this)
    have h2_supp : τ₁ ∈ P.support := hP_supp_mem (by
      have : (w2 : ℝ≥0∞) * Measure.dirac τ₁ {τ₁} ≤ P {τ₁} := le_add_self
      simp only [Measure.dirac_apply_of_mem (Set.mem_singleton τ₁), mul_one] at this
      exact (ENNReal.coe_pos.mpr (by norm_num [w2])).trans_le this)
    have hgF : g ∈ (F : Subgroup G) := by
      rcases hsub h1_supp with ⟨f, hf, hgf⟩
      have hgf' : g * f = 1 := hgf
      have : g = f⁻¹ := eq_inv_of_mul_eq_one_left hgf'
      rw [this]
      exact (F : Subgroup G).inv_mem hf
    have h0F : τ₀ ∈ (F : Subgroup G) := by
      rcases hsub h0_supp with ⟨f, hf, hgf⟩
      have hgf' : g * f = τ₀ := hgf
      rw [← hgf']
      exact (F : Subgroup G).mul_mem hgF hf
    have h2F : τ₁ ∈ (F : Subgroup G) := by
      rcases hsub h2_supp with ⟨f, hf, hgf⟩
      have hgf' : g * f = τ₁ := hgf
      rw [← hgf']
      exact (F : Subgroup G).mul_mem hgF hf
    exact hF (s3_subgroup_top (F : Subgroup G) h0F h2F)
  let U : Measure G := Measure.haarProbMeasure G
  have hU_pt : ∀ g : G, U {g} = 6⁻¹ := by
    have hconst : ∀ g : G, U {g} = U {1} := fun g ↦ by
      have hm : (fun x : G ↦ g⁻¹ * x) ⁻¹' {1} = {g} := by
        ext x
        simp [eq_comm]
      calc U {g} = U ((fun x : G ↦ g⁻¹ * x) ⁻¹' {1}) := by rw [hm]
        _ = (U.map (g⁻¹ * ·)) {1} := (Measure.map_apply (continuous_const_mul g⁻¹).measurable
            (MeasurableSet.singleton 1)).symm
        _ = U {1} := by rw [MeasureTheory.map_mul_left_eq_self]
    have h6 : (6 : ℝ≥0∞) * U {1} = 1 := calc
      (6 : ℝ≥0∞) * U {1} = (Fintype.card G : ℝ≥0∞) * U {1} := by rw [s3_card]; norm_num
      _ = ∑ _ : G, U {1} := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ g : G, U {g} := Finset.sum_congr rfl fun g _ ↦ (hconst g).symm
      _ = U Set.univ := by rw [sum_measure_singleton, Finset.coe_univ]
      _ = 1 := measure_univ
    have h1 : U {1} = 6⁻¹ := calc
      U {1} = (6 : ℝ≥0∞)⁻¹ * ((6 : ℝ≥0∞) * U {1}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = 6⁻¹ := by rw [h6, mul_one]
    intro g
    rw [hconst g, h1]
  have hU_real : ∀ g : G, U.real {g} = 1 / 6 := fun g ↦ by
    rw [Measure.real_def, hU_pt g, ENNReal.toReal_inv]
    norm_num
  have hint_U : ∀ f : G → ℝ, ∫ x, f x ∂U = 1 / 6 * ∑ x : G, f x := fun f ↦ by
    rw [integral_fintype (μ := U) Integrable.of_finite]
    simp_rw [hU_real, smul_eq_mul, ← Finset.mul_sum]
  have hfin : klDiv P U ≠ ⊤ := by
    refine klDiv_ne_top_iff.mpr ⟨Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_,
      Integrable.of_finite⟩
    have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
      have hle : U {g} ≤ U s := measure_mono (Set.singleton_subset_iff.mpr hg)
      rw [hU_pt g, hs0] at hle
      exact ENNReal.inv_ne_zero.mpr (by norm_num) (le_zero_iff.mp hle)
    rw [hs_empty, measure_empty]
  have : IsProbabilityMeasure (mconvPow P 1) := instIsProbabilityMeasureMconvPow P 1
  have hPβ_prob : IsProbabilityMeasure (gibbsMeasure d (-1)) :=
    isProbabilityMeasure_gibbsMeasure hd (-1)
  have hineq := hfor G d hd hr P hsupp hfin (-1) 1
  dsimp only at hineq
  have hm1 : (⟨mconvPow P 1, instIsProbabilityMeasureMconvPow P 1⟩ : ProbabilityMeasure G) =
      ⟨P, hP_prob⟩ := Subtype.ext (mconvPow_one P)
  have hm2 : (⟨mconvPow P 1 ∗ₘ gibbsMeasure d (-1), inferInstance⟩ : ProbabilityMeasure G) =
      ⟨P ∗ₘ gibbsMeasure d (-1), inferInstance⟩ := Subtype.ext (by
    change mconvPow P 1 ∗ₘ gibbsMeasure d (-1) = P ∗ₘ gibbsMeasure d (-1)
    rw [mconvPow_one])
  rw [hm1, hm2] at hineq
  have hrhs : distortionOT d ⟨gibbsMeasure d (-1), isProbabilityMeasure_gibbsMeasure hd (-1)⟩
      ⟨Measure.dirac 1, inferInstance⟩ ≤ gibbsDistortion d (-1) :=
    distortionOT_gibbsMeasure_dirac_one_le hd (-1)
  have hlt : distortionOT d ⟨P ∗ₘ gibbsMeasure d (-1), inferInstance⟩ ⟨P, hP_prob⟩ ≤
      gibbsDistortion d (-1) := hineq.trans hrhs
  have hd1 : ∀ g : G, d (g, 1) = φ g := fun g ↦ by simp [d]
  have he1_lt : Real.exp (-1) < 0.4 := by linarith [Real.exp_neg_one_lt_d9]
  have he1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  have he10_lt : Real.exp (-10) < 1e-3 := calc
    Real.exp (-10) = Real.exp (((10 : ℕ) : ℝ) * (-1)) := by norm_num
    _ = (Real.exp (-1)) ^ 10 := Real.exp_nat_mul (-1) 10
    _ < (0.4 : ℝ) ^ 10 := pow_lt_pow_left₀ he1_lt (Real.exp_pos _).le (by norm_num)
    _ < 1e-3 := by norm_num
  have hsplit : ∀ f : G → ℝ, ∑ x : G, f x =
      f 1 + f τ₀ + ∑ x ∈ (Finset.univ.erase 1).erase τ₀, f x := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 1),
      ← Finset.add_sum_erase (Finset.univ.erase 1) f
        (Finset.mem_erase.mpr ⟨hτ₀_ne1, Finset.mem_univ _⟩), add_assoc]
  have hφ_rest : ∀ x ∈ (Finset.univ.erase (1 : G)).erase τ₀, φ x = 10 := fun x hx ↦ by
    have hne0 : x ≠ τ₀ := (Finset.mem_erase.mp hx).1
    have hne1 : x ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [φ, hne1, hne0]
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφ0 : φ τ₀ = 1 := by simp [φ, hτ₀_ne1]
  have hφconj : φ (τ₁ * τ₀ * τ₁) = 10 := by
    dsimp only [φ]
    split_ifs <;> first | rfl | contradiction
  have hZ_eq : partitionFun d (-1) = 1 / 6 * (1 + Real.exp (-1) + 4 * Real.exp (-10)) := by
    rw [partitionFun_def, hint_U]
    simp_rw [hd1]
    rw [hsplit]
    have hrest : ∑ x ∈ (Finset.univ.erase (1 : G)).erase τ₀, Real.exp (-1 * φ x) =
        4 * Real.exp (-10) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hφ_rest x hx], Finset.sum_const, s3_erase_card,
        nsmul_eq_mul]
      norm_num
    rw [hrest, hφ1, hφ0]
    norm_num
  have hdenom_gt : (4 / 3 : ℝ) < 1 + Real.exp (-1) + 4 * Real.exp (-10) := by
    linarith [Real.exp_pos (-10)]
  have hG_lt : gibbsDistortion d (-1) < 0.5 := by
    rw [gibbsDistortion_eq_div, hint_U]
    simp_rw [hd1]
    rw [hsplit]
    have hrest : ∑ x ∈ (Finset.univ.erase (1 : G)).erase τ₀, φ x * Real.exp (-1 * φ x) =
        40 * Real.exp (-10) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hφ_rest x hx], Finset.sum_const, s3_erase_card,
        nsmul_eq_mul]
      norm_num
      ring
    rw [hrest, hφ1, hφ0, hZ_eq]
    have hnum_eq : 1 / 6 * (0 * Real.exp (-1 * 0) + 1 * Real.exp (-1 * 1) + 40 * Real.exp (-10)) =
        1 / 6 * (Real.exp (-1) + 40 * Real.exp (-10)) := by norm_num
    rw [hnum_eq, mul_div_mul_left _ _ (by norm_num : (1 / 6 : ℝ) ≠ 0),
      div_lt_iff₀ (by positivity)]
    linarith
  let Pβ : Measure G := gibbsMeasure d (-1)
  have hPβ_pt : ∀ g : G,
      Pβ.real {g} = Real.exp (-1 * φ g) / (1 + Real.exp (-1) + 4 * Real.exp (-10)) := fun g ↦ by
    dsimp only [Pβ]
    rw [Measure.real_def, gibbsMeasure_def,
      tilted_apply_eq_ofReal_integral' _ (MeasurableSet.singleton g),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        div_nonneg (Real.exp_pos _).le (integral_exp_pos (integrable_exp_mul_d_one hd (-1))).le),
      integral_div, ← partitionFun_def, Measure.restrict_singleton, integral_smul_measure,
      integral_dirac, smul_eq_mul]
    have hU' : (Measure.haarProbMeasure G).real {g} = 1 / 6 := hU_real g
    rw [← Measure.real_def, hU', hd1, hZ_eq]
    field_simp
  have hPβ_1 : Pβ.real {1} < 0.75 := by
    rw [hPβ_pt 1, hφ1, mul_zero, Real.exp_zero, div_lt_iff₀ (by positivity)]
    linarith
  have hPβ_conj : Pβ.real {τ₁ * τ₀ * τ₁} < 1e-3 := by
    rw [hPβ_pt (τ₁ * τ₀ * τ₁), hφconj, div_lt_iff₀ (by positivity)]
    norm_num
    linarith [Real.exp_pos (-1), Real.exp_pos (-10)]
  let A : Set G := {τ₁, τ₀ * τ₁}
  have hpre : (fun y : G ↦ τ₁ * y) ⁻¹' A = {1, τ₁ * τ₀ * τ₁} := by
    ext y
    simp only [A, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (by
          calc y = τ₁ * (τ₁ * y) := by rw [← mul_assoc, s3_tau1_mul_tau1, one_mul]
            _ = τ₁ * τ₁ := by rw [h]
            _ = 1 := s3_tau1_mul_tau1)
      · exact Or.inr (by
          calc y = τ₁ * (τ₁ * y) := by rw [← mul_assoc, s3_tau1_mul_tau1, one_mul]
            _ = τ₁ * (τ₀ * τ₁) := by rw [h]
            _ = τ₁ * τ₀ * τ₁ := by rw [mul_assoc])
    · rintro (rfl | rfl)
      · exact Or.inl (mul_one τ₁)
      · exact Or.inr (by rw [← mul_assoc, ← mul_assoc, s3_tau1_mul_tau1, one_mul])
  have hconv_A : (P ∗ₘ Pβ) A =
      (w1 : ℝ≥0∞) * Pβ ((fun y ↦ 1 * y) ⁻¹' A) +
        (w1 : ℝ≥0∞) * Pβ ((fun y ↦ τ₀ * y) ⁻¹' A) +
        (w2 : ℝ≥0∞) * Pβ ((fun y ↦ τ₁ * y) ⁻¹' A) := by
    rw [Measure.mconv, Measure.map_apply measurable_mul (show MeasurableSet A from trivial),
      Measure.prod_apply (measurable_mul (show MeasurableSet A from trivial))]
    let fA : G → ℝ≥0∞ := fun x ↦ Pβ ((fun y ↦ x * y) ⁻¹' A)
    have hfA : Measurable fA := fun _ _ ↦ trivial
    change ∫⁻ x, fA x ∂P = _
    simp only [P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hfA]
    rfl
  have h2_le : Pβ ((fun y ↦ τ₁ * y) ⁻¹' A) ≤ Pβ {1} + Pβ {τ₁ * τ₀ * τ₁} := by
    rw [hpre, Set.insert_eq]
    exact measure_union_le {1} {τ₁ * τ₀ * τ₁}
  have h1_le : Pβ ((fun y ↦ 1 * y) ⁻¹' A) ≤ 1 := prob_le_one
  have h0_le : Pβ ((fun y ↦ τ₀ * y) ⁻¹' A) ≤ 1 := prob_le_one
  have hμ_enn : (P ∗ₘ Pβ) A ≤
      (w1 : ℝ≥0∞) * 1 + (w1 : ℝ≥0∞) * 1 + (w2 : ℝ≥0∞) * (Pβ {1} + Pβ {τ₁ * τ₀ * τ₁}) := by
    rw [hconv_A]
    gcongr
  have hμ_A : (P ∗ₘ Pβ).real A < 0.76 := by
    have htoReal := ENNReal.toReal_mono (by finiteness) hμ_enn
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (measure_ne_top Pβ _) (measure_ne_top Pβ _),
      ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.coe_toReal] at htoReal
    simp only [← Measure.real_def] at htoReal
    norm_num [w1, w2] at htoReal
    linarith
  have hP_τ₁ : P.real {τ₁} = 98 / 100 := by
    have h_eq : P {τ₁} = (w2 : ℝ≥0∞) := by
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' 1 (show MeasurableSet {τ₁} from trivial),
        Measure.dirac_apply' τ₀ (show MeasurableSet {τ₁} from trivial),
        Measure.dirac_apply' τ₁ (show MeasurableSet {τ₁} from trivial),
        Set.indicator_of_notMem (by simpa using hτ₁_ne1.symm),
        Set.indicator_of_notMem (by simpa using hτ₁_ne0.symm),
        Set.indicator_of_mem (Set.mem_singleton τ₁)]
      simp
    rw [Measure.real_def, h_eq, ENNReal.coe_toReal]
    norm_num [w2]
  have hPβ_conv_prob : IsProbabilityMeasure (P ∗ₘ Pβ) := inferInstance
  obtain ⟨π, -, hintπ⟩ := exists_optimal_coupling_distortionOT hd
    ⟨P ∗ₘ Pβ, hPβ_conv_prob⟩ ⟨P, hP_prob⟩
  let πM : Measure (G × G) := (π : ProbabilityMeasure (G × G)).toMeasure
  have hπ_fst : πM.fst = P ∗ₘ Pβ := π.2.fst_eq
  have hπ_snd : πM.snd = P := π.2.snd_eq
  have h_univ : πM.real ((Set.univ : Set G) ×ˢ {τ₁}) = 98 / 100 := by
    have hpre_snd : (Set.univ : Set G) ×ˢ ({τ₁} : Set G) = Prod.snd ⁻¹' {τ₁} := by
      ext ⟨x, y⟩; simp
    rw [Measure.real_def, hpre_snd,
      ← Measure.snd_apply (show MeasurableSet ({τ₁} : Set G) from trivial),
      hπ_snd, ← Measure.real_def, hP_τ₁]
  have h_A : πM.real (A ×ˢ {τ₁}) ≤ (P ∗ₘ Pβ).real A := by
    have hsub_fst : A ×ˢ ({τ₁} : Set G) ⊆ Prod.fst ⁻¹' A := fun p hp ↦ hp.1
    rw [Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact (measure_mono hsub_fst).trans_eq
      (by rw [← Measure.fst_apply (show MeasurableSet A from trivial), hπ_fst])
  have h_split_univ : πM.real (A ×ˢ {τ₁}) + πM.real (Aᶜ ×ˢ {τ₁}) =
      πM.real ((Set.univ : Set G) ×ˢ {τ₁}) := by
    have hunion :
        A ×ˢ ({τ₁} : Set G) ∪ Aᶜ ×ˢ ({τ₁} : Set G) = (Set.univ : Set G) ×ˢ ({τ₁} : Set G) := by
      ext ⟨x, y⟩
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (A ×ˢ ({τ₁} : Set G)) (Aᶜ ×ˢ ({τ₁} : Set G)) := by
      rw [Set.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet (Aᶜ ×ˢ ({τ₁} : Set G)) :=
      MeasurableSet.prod (show MeasurableSet Aᶜ from trivial)
        (show MeasurableSet ({τ₁} : Set G) from trivial)
    have h_add := measure_union (μ := πM) hdisj hmeas
    rw [hunion] at h_add
    have := congrArg ENNReal.toReal h_add
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    exact this.symm
  have h_Ac : 0.22 ≤ πM.real (Aᶜ ×ˢ {τ₁}) := by linarith
  have hd_on_Ac : ∀ z ∈ Aᶜ ×ˢ ({τ₁} : Set G), d z = 10 := fun ⟨x, y⟩ ⟨hxA, hy⟩ ↦ by
    have hy_eq : y = τ₁ := Set.mem_singleton_iff.mp hy
    subst hy_eq
    have hx1 : x ≠ τ₁ := fun h ↦ hxA (by simp [A, h])
    have hx2 : x ≠ τ₀ * τ₁ := fun h ↦ hxA (by simp [A, h])
    have hprod1 : x * τ₁⁻¹ ≠ 1 := fun h ↦ hx1 (by
      calc x = (x * τ₁) * τ₁ := by rw [mul_assoc, s3_tau1_mul_tau1, mul_one]
        _ = (x * τ₁⁻¹) * τ₁ := by rw [show τ₁⁻¹ = τ₁ from
            eq_inv_of_mul_eq_one_left s3_tau1_mul_tau1]
        _ = 1 * τ₁ := by rw [h]
        _ = τ₁ := one_mul _)
    have hprod2 : x * τ₁⁻¹ ≠ τ₀ := fun h ↦ hx2 (by
      calc x = (x * τ₁) * τ₁ := by rw [mul_assoc, s3_tau1_mul_tau1, mul_one]
        _ = (x * τ₁⁻¹) * τ₁ := by rw [show τ₁⁻¹ = τ₁ from
            eq_inv_of_mul_eq_one_left s3_tau1_mul_tau1]
        _ = τ₀ * τ₁ := by rw [h])
    simp [d, φ, hprod1, hprod2]
  have hint_Ac : 10 * πM.real (Aᶜ ×ˢ {τ₁}) ≤ ∫ z, d z ∂πM := by
    have hmeas_Ac : MeasurableSet (Aᶜ ×ˢ ({τ₁} : Set G)) :=
      MeasurableSet.prod (show MeasurableSet Aᶜ from trivial)
        (show MeasurableSet ({τ₁} : Set G) from trivial)
    calc 10 * πM.real (Aᶜ ×ˢ {τ₁})
        = ∫ _ in Aᶜ ×ˢ {τ₁}, (10 : ℝ) ∂πM := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ z in Aᶜ ×ˢ {τ₁}, d z ∂πM :=
          setIntegral_congr_fun hmeas_Ac fun z hz ↦ (hd_on_Ac z hz).symm
      _ ≤ ∫ z, d z ∂πM :=
          setIntegral_le_integral Integrable.of_finite (ae_of_all _ fun z ↦ hd.nonneg z.1 z.2)
  have hint_eq : ∫ z, d z ∂πM =
      distortionOT d ⟨P ∗ₘ Pβ, hPβ_conv_prob⟩ ⟨P, hP_prob⟩ := hintπ
  linarith

end DWeakKonvErratum

end Papers.arxiv_0901_0015
