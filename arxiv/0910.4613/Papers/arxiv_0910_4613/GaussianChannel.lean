module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoheng Liu, Yingbin Liang, H. Vincent
   Poor, "Fading Cognitive Multiple-Access Channels With Confidential Messages", arXiv:0910.4613
   (v1), https://arxiv.org/abs/0910.4613. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import PaperLib.Probability.Moments.MeanStdRisk
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_0910_4613.GaussianConverse

/-!
# Section III.A–III.B, Appendix C & Section V: Parallel Gaussian CMAC-CM Secrecy Capacity Region

Formalizes the parallel Gaussian cognitive multiple-access channel with confidential messages
(CMAC-CM) from Section III.A–III.B (`degraded_same_marginals`, `gaussianSecrecyCapacityRegion`,
`sq_sqrt_add_sqrt`), the coupled Gaussian achievability (`achievability_cond_dest_law`,
`achievability_cond_user2_law`, `theorem3_parallel_gaussian_achievability`), coupled Markov-kernel
converse (`theorem3_parallel_gaussian_converse`), and 2-subchannel non-vacuity witness
(`exists_theorem3_coupled_witness`) for Theorem 3 in Appendix C, and the Section V asynchronous
parallel Gaussian secrecy rate region (`asyncGaussianSecrecyRegion`) and `L = 10` benchmark
channel of Liu–Liang–Poor (`arXiv:0910.4613v1`).
-/

@[expose] public section

namespace Papers.arxiv_0910_4613

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section III.A–III.B: Subchannel Partition & Degraded Same-Marginals Equivalence -/

/-- Favorable subchannel index set `A = {j : ν_j < μ_j}` (Section III.A, line 392). -/
noncomputable def gaussianFavSet {L : ℕ} (ν μ : Fin L → ℝ) : Finset (Fin L) :=
  Finset.univ.filter fun j ↦ ν j < μ j
/-- Unfavorable subchannel index set `Aᶜ = {j : μ_j ≤ ν_j}` (Section III.A, line 393). -/
noncomputable def gaussianUnfavSet {L : ℕ} (ν μ : Fin L → ℝ) : Finset (Fin L) :=
  Finset.univ.filter fun j ↦ μ j ≤ ν j
@[simp] theorem mem_gaussianFavSet {L : ℕ} {ν μ : Fin L → ℝ} {j : Fin L} :
    j ∈ gaussianFavSet ν μ ↔ ν j < μ j := by simp [gaussianFavSet]
@[simp] theorem mem_gaussianUnfavSet {L : ℕ} {ν μ : Fin L → ℝ} {j : Fin L} :
    j ∈ gaussianUnfavSet ν μ ↔ μ j ≤ ν j := by simp [gaussianUnfavSet]
theorem disjoint_gaussianFavSet_gaussianUnfavSet {L : ℕ} (ν μ : Fin L → ℝ) :
    Disjoint (gaussianFavSet ν μ) (gaussianUnfavSet ν μ) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (mem_gaussianUnfavSet.mp h2) (mem_gaussianFavSet.mp h1)
theorem gaussianFavSet_union_gaussianUnfavSet {L : ℕ} (ν μ : Fin L → ℝ) :
    gaussianFavSet ν μ ∪ gaussianUnfavSet ν μ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_gaussianFavSet, mem_gaussianUnfavSet, Finset.mem_univ, iff_true]
  exact lt_or_ge (ν j) (μ j)
theorem sum_fav_add_sum_unfav {L : ℕ} (ν μ : Fin L → ℝ) (f : Fin L → ℝ) :
    (∑ j ∈ gaussianFavSet ν μ, f j) + (∑ j ∈ gaussianUnfavSet ν μ, f j) = ∑ j : Fin L, f j := by
  rw [← Finset.sum_union (disjoint_gaussianFavSet_gaussianUnfavSet ν μ),
    gaussianFavSet_union_gaussianUnfavSet]
/-- Marginal conditional output law `p(y_j | x_{1,j}, x_{2,j}) = N(x_1 + x_2, ν_j)` at the
destination in the original parallel Gaussian channel (Eq. 9). -/
noncomputable def origDestOutputLaw (ν_j x₁ x₂ : ℝ) : Measure ℝ :=
  gaussianReal (x₁ + x₂) ν_j.toNNReal
/-- Marginal conditional output law `p(y_{2,j} | x_{1,j}, x_{2,j}) = N(x_1 + x_2, μ_j)` at user 2
in the original parallel Gaussian channel (Eq. 9). -/
noncomputable def origUser2OutputLaw (μ_j x₁ x₂ : ℝ) : Measure ℝ :=
  gaussianReal (x₁ + x₂) μ_j.toNNReal
/-- Physically degraded user-2 output law `Y_{2,j} = Y_j + Z'_{2,j}` for `j ∈ A` (`ν_j < μ_j`)
(Eq. 11). -/
noncomputable def degradedUser2OutputLawFav (ν_j μ_j x₁ x₂ : ℝ) : Measure ℝ :=
  origDestOutputLaw ν_j x₁ x₂ ∗ gaussianReal 0 (μ_j - ν_j).toNNReal
/-- Physically degraded destination output law `Y_j = Y_{2,j} + Z'_j` for `j ∈ Aᶜ` (`μ_j ≤ ν_j`)
(Eq. 12). -/
noncomputable def degradedDestOutputLawUnfav (ν_j μ_j x₁ x₂ : ℝ) : Measure ℝ :=
  origUser2OutputLaw μ_j x₁ x₂ ∗ gaussianReal 0 (ν_j - μ_j).toNNReal
/-- Combined destination output law of the physically degraded parallel Gaussian channel
(Eqs. 11–12). -/
noncomputable def degradedDestOutputLaw (ν_j μ_j x₁ x₂ : ℝ) : Measure ℝ :=
  if ν_j < μ_j then origDestOutputLaw ν_j x₁ x₂ else degradedDestOutputLawUnfav ν_j μ_j x₁ x₂
/-- Combined user-2 output law of the physically degraded parallel Gaussian channel (Eqs. 11–12). -/
noncomputable def degradedUser2OutputLaw (ν_j μ_j x₁ x₂ : ℝ) : Measure ℝ :=
  if ν_j < μ_j then degradedUser2OutputLawFav ν_j μ_j x₁ x₂ else origUser2OutputLaw μ_j x₁ x₂
/-- On a favorable subchannel `j ∈ A` (`0 ≤ ν_j < μ_j`), convolving the destination output with
independent degraded noise `N(0, μ_j - ν_j)` recovers the user-2 marginal law (Eq. 11). -/
theorem degradedUser2OutputLawFav_eq_orig {ν_j μ_j : ℝ} (hν : 0 ≤ ν_j) (hfav : ν_j < μ_j)
    (x₁ x₂ : ℝ) : degradedUser2OutputLawFav ν_j μ_j x₁ x₂ = origUser2OutputLaw μ_j x₁ x₂ := by
  rw [degradedUser2OutputLawFav, origDestOutputLaw, origUser2OutputLaw,
    gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hν (sub_pos.mpr hfav).le,
    add_sub_cancel]
/-- On an unfavorable subchannel `j ∈ Aᶜ` (`0 ≤ μ_j ≤ ν_j`), convolving the user-2 output with
independent degraded noise `N(0, ν_j - μ_j)` recovers the destination marginal law (Eq. 12). -/
theorem degradedDestOutputLawUnfav_eq_orig {ν_j μ_j : ℝ} (hμ : 0 ≤ μ_j) (hunfav : μ_j ≤ ν_j)
    (x₁ x₂ : ℝ) : degradedDestOutputLawUnfav ν_j μ_j x₁ x₂ = origDestOutputLaw ν_j x₁ x₂ := by
  rw [degradedDestOutputLawUnfav, origUser2OutputLaw, origDestOutputLaw,
    gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hμ (sub_nonneg.mpr hunfav),
    add_sub_cancel]
/-- **Degraded Same-Marginals Theorem** (Section III.B, lines 421–429): the physically degraded
parallel Gaussian channel (11)–(12) has identical marginal conditional output laws to the original
parallel Gaussian channel (9) on every subchannel. -/
theorem degraded_same_marginals {ν_j μ_j : ℝ} (hν : 0 ≤ ν_j) (hμ : 0 ≤ μ_j) (x₁ x₂ : ℝ) :
    degradedDestOutputLaw ν_j μ_j x₁ x₂ = origDestOutputLaw ν_j x₁ x₂ ∧
      degradedUser2OutputLaw ν_j μ_j x₁ x₂ = origUser2OutputLaw μ_j x₁ x₂ := by
  rw [degradedDestOutputLaw, degradedUser2OutputLaw]
  split_ifs with hfav
  · exact ⟨rfl, degradedUser2OutputLawFav_eq_orig hν hfav x₁ x₂⟩
  · exact ⟨degradedDestOutputLawUnfav_eq_orig hμ (le_of_not_gt hfav) x₁ x₂, rfl⟩

/-! ### Theorem 3: Power Allocation Set & Parallel Gaussian Secrecy Capacity Region -/

/-- The power constraint set `P(P_1, P_2)` of power allocation vectors `p : Fin L → ℝ × ℝ × ℝ`
with components `(a_j, b_j, p_{2,j})` (Eq. 14). -/
def gaussianPowerSet {L : ℕ} (ν μ : Fin L → ℝ) (P₁ P₂ : ℝ) : Set (Fin L → ℝ × ℝ × ℝ) :=
  {p | (∀ j : Fin L, 0 ≤ (p j).1 ∧ 0 ≤ (p j).2.1 ∧ 0 ≤ (p j).2.2) ∧
    (∀ j ∈ gaussianUnfavSet ν μ, (p j).2.1 = 0) ∧
    (∑ j : Fin L, ((p j).1 + (p j).2.1) ≤ P₁) ∧
    (∑ j : Fin L, (p j).2.2 ≤ P₂)}
/-- Single-subchannel confidential rate bound in bits (base-2 logarithm, Eq. 13). -/
noncomputable def subchannelConfRate (ν_j μ_j b_j : ℝ) : ℝ :=
  2⁻¹ * (Real.logb 2 (1 + b_j / ν_j) - Real.logb 2 (1 + b_j / μ_j))
theorem subchannelConfRate_def (ν_j μ_j b_j : ℝ) :
    subchannelConfRate ν_j μ_j b_j =
      2⁻¹ * (Real.logb 2 (1 + b_j / ν_j) - Real.logb 2 (1 + b_j / μ_j)) := rfl
/-- Single-subchannel confidential rate bound in nats (natural logarithm, Appendix C). -/
noncomputable def subchannelConfRateNats (ν_j μ_j b_j : ℝ) : ℝ :=
  2⁻¹ * (Real.log (1 + b_j / ν_j) - Real.log (1 + b_j / μ_j))
theorem subchannelConfRateNats_def (ν_j μ_j b_j : ℝ) :
    subchannelConfRateNats ν_j μ_j b_j =
      2⁻¹ * (Real.log (1 + b_j / ν_j) - Real.log (1 + b_j / μ_j)) := rfl
/-- Single-subchannel common rate bound in bits (base-2 logarithm, Eq. 13). -/
noncomputable def gaussianSubchannelCommonRate (ν_j a_j b_j p₂_j : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) / (b_j + ν_j))
theorem gaussianSubchannelCommonRate_def (ν_j a_j b_j p₂_j : ℝ) :
    gaussianSubchannelCommonRate ν_j a_j b_j p₂_j =
      2⁻¹ * Real.logb 2 (1 + (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) / (b_j + ν_j)) := rfl
/-- Single-subchannel common rate bound on `j ∈ Aᶜ` (`b_j = 0`) in bits (Eq. 13). -/
noncomputable def subchannelCommonRateUnfav (ν_j a_j p₂_j : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) / ν_j)
theorem subchannelCommonRateUnfav_def (ν_j a_j p₂_j : ℝ) :
    subchannelCommonRateUnfav ν_j a_j p₂_j =
      2⁻¹ * Real.logb 2 (1 + (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) / ν_j) := rfl
/-- Single-subchannel common rate bound in nats (natural logarithm, Appendix C). -/
noncomputable def subchannelCommonRateNats (ν_j a_j b_j p₂_j : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) / (b_j + ν_j))
theorem subchannelCommonRateNats_def (ν_j a_j b_j p₂_j : ℝ) :
    subchannelCommonRateNats ν_j a_j b_j p₂_j =
      2⁻¹ * Real.log (1 + (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) / (b_j + ν_j)) := rfl
@[simp] theorem gaussianSubchannelCommonRate_zero_b (ν_j a_j p₂_j : ℝ) :
    gaussianSubchannelCommonRate ν_j a_j 0 p₂_j = subchannelCommonRateUnfav ν_j a_j p₂_j := by
  simp [gaussianSubchannelCommonRate, subchannelCommonRateUnfav]
@[simp] theorem subchannelConfRate_zero (ν_j μ_j : ℝ) : subchannelConfRate ν_j μ_j 0 = 0 := by
  simp [subchannelConfRate]
theorem subchannelConfRate_eq_div_log_two (ν_j μ_j b_j : ℝ) :
    subchannelConfRate ν_j μ_j b_j = subchannelConfRateNats ν_j μ_j b_j / Real.log 2 := by
  simp only [subchannelConfRate, subchannelConfRateNats, Real.logb]; ring
theorem gaussianSubchannelCommonRate_eq_div_log_two (ν_j a_j b_j p₂_j : ℝ) :
    gaussianSubchannelCommonRate ν_j a_j b_j p₂_j =
      subchannelCommonRateNats ν_j a_j b_j p₂_j / Real.log 2 := by
  simp only [gaussianSubchannelCommonRate, subchannelCommonRateNats, Real.logb]; ring
theorem sq_sqrt_add_sqrt {a p₂ : ℝ} (ha : 0 ≤ a) (hp₂ : 0 ≤ p₂) :
    (Real.sqrt a + Real.sqrt p₂) ^ 2 = a + p₂ + 2 * Real.sqrt (a * p₂) := by
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hp₂, Real.sqrt_mul ha]; ring
/-- Total confidential rate bound across favorable subchannels `j ∈ A` (Eq. 13). -/
noncomputable def totalConfRate {L : ℕ} (ν μ : Fin L → ℝ) (p : Fin L → ℝ × ℝ × ℝ) : ℝ :=
  ∑ j ∈ gaussianFavSet ν μ, subchannelConfRate (ν j) (μ j) (p j).2.1
theorem totalConfRate_def {L : ℕ} (ν μ : Fin L → ℝ) (p : Fin L → ℝ × ℝ × ℝ) :
    totalConfRate ν μ p = ∑ j ∈ gaussianFavSet ν μ, subchannelConfRate (ν j) (μ j) (p j).2.1 := rfl
/-- Total common rate bound across `j ∈ A` and `j ∈ Aᶜ` (Eq. 13). -/
noncomputable def totalCommonRate {L : ℕ} (ν μ : Fin L → ℝ) (p : Fin L → ℝ × ℝ × ℝ) : ℝ :=
  (∑ j ∈ gaussianFavSet ν μ, gaussianSubchannelCommonRate (ν j) (p j).1 (p j).2.1 (p j).2.2) +
    (∑ j ∈ gaussianUnfavSet ν μ, subchannelCommonRateUnfav (ν j) (p j).1 (p j).2.2)
theorem totalCommonRate_def {L : ℕ} (ν μ : Fin L → ℝ) (p : Fin L → ℝ × ℝ × ℝ) :
    totalCommonRate ν μ p =
      (∑ j ∈ gaussianFavSet ν μ, gaussianSubchannelCommonRate (ν j) (p j).1 (p j).2.1 (p j).2.2) +
        (∑ j ∈ gaussianUnfavSet ν μ, subchannelCommonRateUnfav (ν j) (p j).1 (p j).2.2) := rfl
theorem totalCommonRate_eq_sum_univ {L : ℕ} {ν μ : Fin L → ℝ} {p : Fin L → ℝ × ℝ × ℝ}
    (hb : ∀ j ∈ gaussianUnfavSet ν μ, (p j).2.1 = 0) :
    totalCommonRate ν μ p =
      ∑ j : Fin L, gaussianSubchannelCommonRate (ν j) (p j).1 (p j).2.1 (p j).2.2 := by
  rw [totalCommonRate, ← sum_fav_add_sum_unfav ν μ]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [hb j hj, gaussianSubchannelCommonRate_zero_b])
/-- **Parallel Gaussian Secrecy Capacity Region** `C_s^[G]` (Theorem 3, Eq. 13). -/
def gaussianSecrecyCapacityRegion {L : ℕ} (ν μ : Fin L → ℝ) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  {R | ∃ p ∈ gaussianPowerSet ν μ P₁ P₂,
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.2 ≤ totalConfRate ν μ p ∧ R.1 ≤ totalCommonRate ν μ p}
theorem subchannelConfRate_nonneg {ν_j μ_j b_j : ℝ} (hν : 0 < ν_j) (hfav : ν_j < μ_j)
    (hb : 0 ≤ b_j) : 0 ≤ subchannelConfRate ν_j μ_j b_j := by
  have hμ : 0 < μ_j := hν.trans hfav
  rw [subchannelConfRate_eq_div_log_two, subchannelConfRateNats]
  refine div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ?_)) (Real.log_pos one_lt_two).le
  exact Real.log_le_log (by positivity) (by linarith [div_le_div_of_nonneg_left hb hν hfav.le])
theorem gaussianSubchannelCommonRate_nonneg {ν_j a_j b_j p₂_j : ℝ} (hν : 0 < ν_j) (ha : 0 ≤ a_j)
    (hb : 0 ≤ b_j) (hp₂ : 0 ≤ p₂_j) : 0 ≤ gaussianSubchannelCommonRate ν_j a_j b_j p₂_j := by
  rw [gaussianSubchannelCommonRate_eq_div_log_two, subchannelCommonRateNats]
  refine div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg ?_)) (Real.log_pos one_lt_two).le
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))
/-- Every power allocation `p ∈ P(P_1, P_2)` achieves the boundary rate pair
`(totalCommonRate ν μ p, totalConfRate ν μ p) ∈ C_s^[G]` when `0 < ν_j` for all `j`. -/
theorem ratePair_mem_gaussianSecrecyCapacityRegion {L : ℕ} {ν μ : Fin L → ℝ} {P₁ P₂ : ℝ}
    (hν : ∀ j, 0 < ν j) {p : Fin L → ℝ × ℝ × ℝ} (hp : p ∈ gaussianPowerSet ν μ P₁ P₂) :
    (totalCommonRate ν μ p, totalConfRate ν μ p) ∈ gaussianSecrecyCapacityRegion ν μ P₁ P₂ := by
  refine ⟨p, hp, ?_, Finset.sum_nonneg fun j hj ↦
    subchannelConfRate_nonneg (hν j) (mem_gaussianFavSet.mp hj) (hp.1 j).2.1, le_rfl, le_rfl⟩
  rw [Prod.fst, totalCommonRate_eq_sum_univ hp.2.1]
  exact Finset.sum_nonneg fun j _ ↦
    gaussianSubchannelCommonRate_nonneg (hν j) (hp.1 j).1 (hp.1 j).2.1 (hp.1 j).2.2

/-! ### Appendix C: Achievability via Superposition Gaussian Coding -/

/-- Superposition power allocation `a_j = α_j p_{1,j}`, `b_j = (1 - α_j) p_{1,j}` from Appendix C
(Eq. 68, lines 1060–1067) with `α_j ∈ [0, 1]` and `α_j = 1` on `j ∈ Aᶜ`. -/
def superpositionPowerAlloc {L : ℕ} (α p₁ p₂ : Fin L → ℝ) (j : Fin L) : ℝ × ℝ × ℝ :=
  (α j * p₁ j, (1 - α j) * p₁ j, p₂ j)
theorem superpositionPowerAlloc_mem_gaussianPowerSet {L : ℕ} {ν μ α p₁ p₂ : Fin L → ℝ} {P₁ P₂ : ℝ}
    (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∀ j, α j ≤ 1)
    (hα_unfav : ∀ j ∈ gaussianUnfavSet ν μ, α j = 1)
    (hp₁ : ∀ j, 0 ≤ p₁ j) (hp₂ : ∀ j, 0 ≤ p₂ j)
    (hsum₁ : ∑ j : Fin L, p₁ j ≤ P₁) (hsum₂ : ∑ j : Fin L, p₂ j ≤ P₂) :
    superpositionPowerAlloc α p₁ p₂ ∈ gaussianPowerSet ν μ P₁ P₂ := by
  refine ⟨fun j ↦ ⟨mul_nonneg (hα0 j) (hp₁ j), mul_nonneg (sub_nonneg.mpr (hα1 j)) (hp₁ j),
    hp₂ j⟩, fun j hj ↦ by simp [superpositionPowerAlloc, hα_unfav j hj], ?_, hsum₂⟩
  have hsum_eq : (∑ j : Fin L, (α j * p₁ j + (1 - α j) * p₁ j)) = ∑ j : Fin L, p₁ j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  simpa [superpositionPowerAlloc, hsum_eq] using hsum₁
/-- Appendix C Achievability (Eq. 68): under the jointly Gaussian superposition input law, the
marginal destination output `Y_j = X_{1,j} + X_{2,j} + Z_j` has law
`N(0, a_j + p_{2,j} + 2√(a_j p_{2,j}) + b_j + ν_j)`. -/
theorem achievability_marginal_dest_law {a_j b_j p₂_j ν_j : ℝ} (ha : 0 ≤ a_j) (hb : 0 ≤ b_j)
    (hp₂ : 0 ≤ p₂_j) (hν : 0 ≤ ν_j) :
    gaussianReal 0 (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)).toNNReal ∗
        gaussianReal 0 b_j.toNNReal ∗ gaussianReal 0 ν_j.toNNReal =
      gaussianReal 0 (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) + b_j + ν_j).toNNReal := by
  have hc : 0 ≤ a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) := by positivity
  rw [gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal, add_zero, add_zero,
    ← add_assoc, ← Real.toNNReal_add hc hb, ← Real.toNNReal_add (add_nonneg hc hb) hν]
/-- Appendix C Achievability (Eq. 68): conditional on `(X_{2,j}, Q_j)` with combined common mean
`m_c`, the destination output `Y_j | X_{2,j}` has law `N(m_c, b_j + ν_j)`. -/
theorem achievability_cond_dest_law (m_c : ℝ) {b_j ν_j : ℝ} (hb : 0 ≤ b_j) (hν : 0 ≤ ν_j) :
    gaussianReal m_c b_j.toNNReal ∗ gaussianReal 0 ν_j.toNNReal =
      gaussianReal m_c (b_j + ν_j).toNNReal := by
  rw [gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hb hν]
/-- Appendix C Achievability (Eq. 68): conditional on `(X_{2,j}, Q_j)` with combined common mean
`m_c`, the user-2 output `Y_{2,j} | X_{2,j}` has law `N(m_c, b_j + μ_j)`. -/
theorem achievability_cond_user2_law (m_c : ℝ) {b_j μ_j : ℝ} (hb : 0 ≤ b_j) (hμ : 0 ≤ μ_j) :
    gaussianReal m_c b_j.toNNReal ∗ gaussianReal 0 μ_j.toNNReal =
      gaussianReal m_c (b_j + μ_j).toNNReal := by
  rw [gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hb hμ]
private lemma toReal_diffEntropy_gaussianReal (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (diffEntropy (gaussianReal m v.toNNReal)).toReal =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  rw [diffEntropy_gaussianReal m (Real.toNNReal_pos.mpr hv).ne', EReal.toReal_coe,
    Real.coe_toNNReal _ hv.le]
/-- Appendix C Achievability (Eq. 68): the single-subchannel mutual information
`I(Q_j, X_{2,j}; Y_j) = (h(Y_j) - h(Y_j | X_{2,j}, Q_j)) / ln 2` under the superposition Gaussian
input distribution evaluates to `gaussianSubchannelCommonRate ν_j a_j b_j p₂_j`. -/
theorem achievability_common_rate_from_diffEntropy (m_c : ℝ) {a_j b_j p₂_j ν_j : ℝ}
    (ha : 0 ≤ a_j) (hb : 0 ≤ b_j) (hp₂ : 0 ≤ p₂_j) (hν : 0 < ν_j) :
    ((diffEntropy (gaussianReal 0
        (a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) + b_j + ν_j).toNNReal)).toReal -
      (diffEntropy (gaussianReal m_c (b_j + ν_j).toNNReal)).toReal) / Real.log 2 =
      gaussianSubchannelCommonRate ν_j a_j b_j p₂_j := by
  have hc : 0 ≤ a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) := by positivity
  have hbn : 0 < b_j + ν_j := by linarith
  have htot : 0 < a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) + b_j + ν_j := by linarith
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [toReal_diffEntropy_gaussianReal 0 htot, toReal_diffEntropy_gaussianReal m_c hbn,
    gaussianSubchannelCommonRate_eq_div_log_two, subchannelCommonRateNats]
  congr 1
  rw [← mul_sub, ← Real.log_div (mul_pos h2pe htot).ne' (mul_pos h2pe hbn).ne']
  congr 2; field_simp [h2pe.ne', hbn.ne']; ring
/-- Appendix C Achievability (Eq. 68): the single-subchannel confidential mutual information
difference `(I(X_{1,j}; Y_j | X_{2,j}, Q_j) - I(X_{1,j}; Y_{2,j} | X_{2,j}, Q_j)) / ln 2` under
the superposition Gaussian input distribution evaluates to `subchannelConfRate ν_j μ_j b_j`. -/
theorem achievability_conf_rate_from_diffEntropy (m_c : ℝ) {b_j ν_j μ_j : ℝ}
    (hb : 0 ≤ b_j) (hν : 0 < ν_j) (hμ : 0 < μ_j) :
    (((diffEntropy (gaussianReal m_c (b_j + ν_j).toNNReal)).toReal -
        (diffEntropy (gaussianReal 0 ν_j.toNNReal)).toReal) -
      ((diffEntropy (gaussianReal m_c (b_j + μ_j).toNNReal)).toReal -
        (diffEntropy (gaussianReal 0 μ_j.toNNReal)).toReal)) / Real.log 2 =
      subchannelConfRate ν_j μ_j b_j := by
  have hbn : 0 < b_j + ν_j := by linarith
  have hbm : 0 < b_j + μ_j := by linarith
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [toReal_diffEntropy_gaussianReal m_c hbn, toReal_diffEntropy_gaussianReal 0 hν,
    toReal_diffEntropy_gaussianReal m_c hbm, toReal_diffEntropy_gaussianReal 0 hμ,
    subchannelConfRate_eq_div_log_two, subchannelConfRateNats]
  congr 1
  have h1 : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (b_j + ν_j)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_j) = 2⁻¹ * Real.log (1 + b_j / ν_j) := by
    rw [← mul_sub, ← Real.log_div (mul_pos h2pe hbn).ne' (mul_pos h2pe hν).ne']
    congr 2; field_simp [h2pe.ne', hν.ne']; ring
  have h2 : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (b_j + μ_j)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * μ_j) = 2⁻¹ * Real.log (1 + b_j / μ_j) := by
    rw [← mul_sub, ← Real.log_div (mul_pos h2pe hbm).ne' (mul_pos h2pe hμ).ne']
    congr 2; field_simp [h2pe.ne', hμ.ne']; ring
  linarith

/-! ### Appendix C: Converse via Gaussian Max-Entropy & 1D EPI -/

/-- Variance bound for the sum of two square-integrable channel inputs `X₁, X₂` with variances at
most `p₁, p₂` (Appendix C, lines 1091–1095): `Var[X₁ + X₂; P] ≤ p₁ + p₂ + 2√(p₁ p₂)`. -/
theorem variance_add_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    {p₁ p₂ : ℝ} (hp₁ : Var[X₁; P] ≤ p₁) (hp₂ : Var[X₂; P] ≤ p₂) :
    Var[X₁ + X₂; P] ≤ p₁ + p₂ + 2 * Real.sqrt (p₁ * p₂) := by
  have hp₁_nn : 0 ≤ p₁ := (variance_nonneg X₁ P).trans hp₁
  have hp₂_nn : 0 ≤ p₂ := (variance_nonneg X₂ P).trans hp₂
  have hstd := (sqrt_variance_add_le hX₁ hX₂).trans
    (add_le_add (Real.sqrt_le_sqrt hp₁) (Real.sqrt_le_sqrt hp₂))
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hstd
  rwa [← sq, ← sq, Real.sq_sqrt (variance_nonneg (X₁ + X₂) P),
    sq_sqrt_add_sqrt hp₁_nn hp₂_nn] at hsq
private lemma variance_conv_gaussianReal_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (t : ℝ≥0) : Var[id; P ∗ gaussianReal 0 t] = Var[id; P] + t := by
  rw [Measure.conv, variance_map aemeasurable_id measurable_add.aemeasurable]
  simpa using variance_add_prod h2 (memLp_id_gaussianReal 2)
private lemma toReal_diffEntropy_conv_gaussianReal_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {v t : ℝ} (hv : Var[id; P] ≤ v) (ht : 0 < t) :
    (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + t)) := by
  have hv_nn : 0 ≤ v := (variance_nonneg id P).trans hv
  have hvt_pos : 0 < v + t := add_pos_of_nonneg_of_pos hv_nn ht
  have hQ2 := memLp_id_two_conv_gaussianReal h2 t.toNNReal
  have hρ := hasLocationScore_gaussianSmoothedScore P (Real.toNNReal_pos.mpr ht).ne'
  have hvar : Var[id; P ∗ gaussianReal 0 t.toNNReal] ≤ v + t := by
    rw [variance_conv_gaussianReal_eq h2 t.toNNReal, Real.coe_toNNReal _ ht.le]
    exact add_le_add_left hv t
  exact EReal.toReal_le_toReal (diffEntropy_le_of_variance_le hQ2 hvt_pos hvar)
    (hρ.diffEntropy_ne_bot hQ2) (EReal.coe_ne_top _)
/-- **Appendix C Converse on `j ∈ Aᶜ`** (Eq. 71): for any square-integrable
sum-input law `P_S` with `Var[id; P_S] ≤ p_{1,j} + p_{2,j} + 2√(p_{1,j} p_{2,j})`, the output
`Y_j ~ P_S ∗ N(0, ν_j)` satisfies
`h(Y_j) - h(Z_j) ≤ 2⁻¹ * log(1 + (p_{1,j} + p_{2,j} + 2√(p_{1,j} p_{2,j})) / ν_j)`. -/
theorem converse_unfav_subchannel_bound {P_S : Measure ℝ} [IsProbabilityMeasure P_S]
    (hS2 : MemLp id 2 P_S) {p₁ p₂ ν_j : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hν : 0 < ν_j)
    (hvar : Var[id; P_S] ≤ p₁ + p₂ + 2 * Real.sqrt (p₁ * p₂)) :
    (diffEntropy (P_S ∗ gaussianReal 0 ν_j.toNNReal)).toReal -
        (diffEntropy (gaussianReal 0 ν_j.toNNReal)).toReal ≤
      subchannelCommonRateNats ν_j p₁ 0 p₂ := by
  have hub := toReal_diffEntropy_conv_gaussianReal_le hS2 hvar hν
  rw [toReal_diffEntropy_gaussianReal 0 hν, subchannelCommonRateNats, zero_add]
  have hc_nn : 0 ≤ p₁ + p₂ + 2 * Real.sqrt (p₁ * p₂) := by positivity
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlog : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (p₁ + p₂ + 2 * Real.sqrt (p₁ * p₂) +
      ν_j)) - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_j) =
      2⁻¹ * Real.log (1 + (p₁ + p₂ + 2 * Real.sqrt (p₁ * p₂)) / ν_j) := by
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [h2pe.ne', hν.ne']; ring
  linarith
/-- **Appendix C Subchannel `j ∈ A` Entropy Decomposition** (Eq. 72). -/
theorem converse_fav_subchannel_decomposition (γ₁ hY hY_cond hY2_cond : ℝ) {ν_j μ_j : ℝ}
    (hν : 0 < ν_j) (hμ : 0 < μ_j) :
    (hY - hY_cond) +
        γ₁ * (hY_cond - (diffEntropy (gaussianReal 0 ν_j.toNNReal)).toReal) -
        γ₁ * (hY2_cond - (diffEntropy (gaussianReal 0 μ_j.toNNReal)).toReal) =
      hY + (γ₁ - 1) * hY_cond - γ₁ * hY2_cond + (γ₁ / 2) * Real.log (μ_j / ν_j) := by
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [toReal_diffEntropy_gaussianReal 0 hν, toReal_diffEntropy_gaussianReal 0 hμ]
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * μ_j) -
      Real.log (2 * Real.pi * Real.exp 1 * ν_j) = Real.log (μ_j / ν_j) := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [h2pe.ne']
  rw [← hlog]; ring
/-- **Appendix C Coupled Converse on `j ∈ A`** (Eqs. 72–78): given a coupled
subchannel input law `(μQX₂, κ₁)` satisfying the second-moment power bounds `p₁`, `p₂`, the
conditional 1D EPI (`condDiffEntropy_epi_bound`) and coupled sum-variance bound
(`variance_sumLaw_le`) produce `α_j ∈ [0, 1]` bounding the weighted subchannel mutual information
for all `γ₁ ≥ 0`. -/
theorem converse_fav_coupled_bound {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    (hX₂ : MemLp (fun w : α × ℝ ↦ w.2) 2 μQX₂)
    {γ₁ p₁ p₂ ν_j μ_j : ℝ} (hγ : 0 ≤ γ₁) (hν : 0 < ν_j) (hfav : ν_j < μ_j)
    (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁) (hp₂ : ∫ w, w.2 ^ 2 ∂μQX₂ ≤ p₂)
    (hEnt_ν : Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗ gaussianReal 0 ν_j.toNNReal)).toReal) μQX₂)
    (hEnt_μ : Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗ gaussianReal 0 μ_j.toNNReal)).toReal) μQX₂) :
    ∃ α_j : ℝ, 0 ≤ α_j ∧ α_j ≤ 1 ∧
      (diffEntropy (sumLaw μQX₂ κ₁ ∗ gaussianReal 0 ν_j.toNNReal)).toReal +
          (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ ν_j -
          γ₁ * condDiffEntropy μQX₂ κ₁ μ_j +
          (γ₁ / 2) * Real.log (μ_j / ν_j) ≤
        subchannelCommonRateNats ν_j (α_j * p₁) ((1 - α_j) * p₁) p₂ +
          γ₁ * subchannelConfRateNats ν_j μ_j ((1 - α_j) * p₁) := by
  have := isProbabilityMeasure_sumLaw μQX₂ κ₁
  obtain ⟨hcv_nn, hcv_le⟩ := condVar_nonneg_and_le hX₁ hp₁
  have hp₁_nn : 0 ≤ p₁ := hcv_nn.trans hcv_le
  have hp₂_nn : 0 ≤ p₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp₂
  obtain ⟨v_tilde, hv_nn, hv_le_cv, hepi⟩ :=
    condDiffEntropy_epi_bound hX₁ hγ hν hfav hEnt_ν hEnt_μ
  have hv_le_p₁ : v_tilde ≤ p₁ := hv_le_cv.trans hcv_le
  set α_j : ℝ := if p₁ = 0 then 1 else 1 - v_tilde / p₁
  have hα0 : 0 ≤ α_j := by
    dsimp only [α_j]; split_ifs with hp0
    · exact zero_le_one
    · rw [sub_nonneg, div_le_one (hp₁_nn.lt_of_ne' hp0)]; exact hv_le_p₁
  have hα1 : α_j ≤ 1 := by
    dsimp only [α_j]; split_ifs with hp0
    · exact le_rfl
    · exact sub_le_self 1 (div_nonneg hv_nn hp₁_nn)
  have hb_eq : (1 - α_j) * p₁ = v_tilde := by
    dsimp only [α_j]; split_ifs with hp0
    · subst hp0; linarith
    · rw [sub_sub_cancel, div_mul_cancel₀ _ hp0]
  have ha_ge : p₁ - condVar μQX₂ κ₁ ≤ α_j * p₁ := by linarith [hv_le_cv, hb_eq]
  have hvarS : Var[id; sumLaw μQX₂ κ₁] ≤
      α_j * p₁ + p₂ + 2 * Real.sqrt (α_j * p₁ * p₂) + v_tilde := by
    have hvar := variance_sumLaw_le hX₁ hX₂ hp₁ hp₂
    have hsqrt : Real.sqrt ((p₁ - condVar μQX₂ κ₁) * p₂) ≤ Real.sqrt (α_j * p₁ * p₂) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha_ge hp₂_nn)
    linarith
  have hYS := toReal_diffEntropy_conv_gaussianReal_le (memLp_id_sumLaw hX₁ hX₂) hvarS hν
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hμ : 0 < μ_j := hν.trans hfav
  have hbn : 0 < v_tilde + ν_j := by linarith
  have hbm : 0 < v_tilde + μ_j := by linarith
  have hc_nn : 0 ≤ α_j * p₁ + p₂ + 2 * Real.sqrt (α_j * p₁ * p₂) := by positivity
  refine ⟨α_j, hα0, hα1, ?_⟩
  rw [hb_eq, subchannelCommonRateNats, subchannelConfRateNats]
  have hlog_c : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
      (α_j * p₁ + p₂ + 2 * Real.sqrt (α_j * p₁ * p₂) + v_tilde + ν_j)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_j)) =
      2⁻¹ * Real.log (1 + (α_j * p₁ + p₂ + 2 * Real.sqrt (α_j * p₁ * p₂)) / (v_tilde + ν_j)) := by
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [h2pe.ne', hbn.ne']; ring
  have hlog_s : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_j)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + μ_j)) + 2⁻¹ * Real.log (μ_j / ν_j) =
      2⁻¹ * (Real.log (1 + v_tilde / ν_j) - Real.log (1 + v_tilde / μ_j)) := by
    have h1 : Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_j)) =
        Real.log (2 * Real.pi * Real.exp 1 * ν_j) + Real.log (1 + v_tilde / ν_j) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hν.ne']; ring
    have h2 : Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + μ_j)) =
        Real.log (2 * Real.pi * Real.exp 1 * μ_j) + Real.log (1 + v_tilde / μ_j) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hμ.ne']; ring
    have h3 : Real.log (μ_j / ν_j) =
        Real.log (2 * Real.pi * Real.exp 1 * μ_j) - Real.log (2 * Real.pi * Real.exp 1 * ν_j) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [h2pe.ne']
    rw [h1, h2, h3]; ring
  rw [← hlog_c, ← hlog_s]; linarith

/-- **Theorem 3 Coupled Converse (Eq. 13, Appendix C Eqs. 69–78)**: for any `γ₁ ≥ 0`
and any coupled subchannel input laws `(μQX₂ j, κ₁ j)` on measurable auxiliary spaces `α j`
satisfying the average power constraints `∑ p_{1,j} ≤ P₁`, `∑ p_{2,j} ≤ P₂` and standard `L²` /
integrability regularity, there exists a valid power allocation `p ∈ P(P₁, P₂)` bounding the
weighted sum of coupled subchannel mutual informations by
`(totalCommonRate ν μ p + γ₁ * totalConfRate ν μ p) * log 2`. -/
theorem theorem3_parallel_gaussian_converse {L : ℕ} {α : Fin L → Type*}
    [∀ j, MeasurableSpace (α j)] {ν μ p₁ p₂ : Fin L → ℝ} {P₁ P₂ γ₁ : ℝ}
    (μQX₂ : ∀ j, Measure (α j × ℝ)) [∀ j, IsProbabilityMeasure (μQX₂ j)]
    (κ₁ : ∀ j, Kernel (α j × ℝ) ℝ) [∀ j, IsMarkovKernel (κ₁ j)]
    (hX₁ : ∀ j, MemLp (fun z : (α j × ℝ) × ℝ ↦ z.2) 2 (jointLaw (μQX₂ j) (κ₁ j)))
    (hX₂ : ∀ j, MemLp (fun w : α j × ℝ ↦ w.2) 2 (μQX₂ j))
    (hγ : 0 ≤ γ₁) (hν : ∀ j, 0 < ν j)
    (hp₁ : ∀ j, ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ j w)) ∂(μQX₂ j) ≤ p₁ j)
    (hp₂ : ∀ j, ∫ w, w.2 ^ 2 ∂(μQX₂ j) ≤ p₂ j)
    (hsum₁ : ∑ j : Fin L, p₁ j ≤ P₁) (hsum₂ : ∑ j : Fin L, p₂ j ≤ P₂)
    (hEnt_ν : ∀ j ∈ gaussianFavSet ν μ, Integrable
      (fun w ↦ (diffEntropy (κ₁ j w ∗ gaussianReal 0 (ν j).toNNReal)).toReal) (μQX₂ j))
    (hEnt_μ : ∀ j ∈ gaussianFavSet ν μ, Integrable
      (fun w ↦ (diffEntropy (κ₁ j w ∗ gaussianReal 0 (μ j).toNNReal)).toReal) (μQX₂ j)) :
    ∃ p ∈ gaussianPowerSet ν μ P₁ P₂,
      (∑ j ∈ gaussianFavSet ν μ,
          ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal +
            (γ₁ - 1) * condDiffEntropy (μQX₂ j) (κ₁ j) (ν j) -
            γ₁ * condDiffEntropy (μQX₂ j) (κ₁ j) (μ j) +
            (γ₁ / 2) * Real.log (μ j / ν j))) +
        (∑ j ∈ gaussianUnfavSet ν μ,
          ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal -
            (diffEntropy (gaussianReal 0 (ν j).toNNReal)).toReal)) ≤
        (totalCommonRate ν μ p + γ₁ * totalConfRate ν μ p) * Real.log 2 := by
  have hp₁_nn : ∀ j, 0 ≤ p₁ j := fun j ↦
    (condVar_nonneg_and_le (hX₁ j) (hp₁ j)).1.trans (condVar_nonneg_and_le (hX₁ j) (hp₁ j)).2
  have hp₂_nn : ∀ j, 0 ≤ p₂ j := fun j ↦
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hp₂ j)
  have hex (j : Fin L) : ∃ α_j : ℝ, 0 ≤ α_j ∧ α_j ≤ 1 ∧
      (j ∈ gaussianUnfavSet ν μ → α_j = 1) ∧
      (j ∈ gaussianFavSet ν μ →
        (diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal +
          (γ₁ - 1) * condDiffEntropy (μQX₂ j) (κ₁ j) (ν j) -
          γ₁ * condDiffEntropy (μQX₂ j) (κ₁ j) (μ j) +
          (γ₁ / 2) * Real.log (μ j / ν j) ≤
        subchannelCommonRateNats (ν j) (α_j * p₁ j) ((1 - α_j) * p₁ j) (p₂ j) +
          γ₁ * subchannelConfRateNats (ν j) (μ j) ((1 - α_j) * p₁ j)) := by
    by_cases hj : j ∈ gaussianFavSet ν μ
    · obtain ⟨α_j, h0, h1, hbd⟩ := converse_fav_coupled_bound (hX₁ j) (hX₂ j) hγ (hν j)
        (mem_gaussianFavSet.mp hj) (hp₁ j) (hp₂ j) (hEnt_ν j hj) (hEnt_μ j hj)
      exact ⟨α_j, h0, h1, fun hun ↦ False.elim (Finset.disjoint_left.mp
        (disjoint_gaussianFavSet_gaussianUnfavSet ν μ) hj hun), fun _ ↦ hbd⟩
    · exact ⟨1, zero_le_one, le_rfl, fun _ ↦ rfl, fun hfav ↦ False.elim (hj hfav)⟩
  choose α_vec hα0 hα1 hα_unfav hα_fav using hex
  refine ⟨superpositionPowerAlloc α_vec p₁ p₂,
    superpositionPowerAlloc_mem_gaussianPowerSet hα0 hα1 hα_unfav hp₁_nn hp₂_nn hsum₁ hsum₂, ?_⟩
  have hfav_sum := Finset.sum_le_sum fun j hj ↦ hα_fav j hj
  have hunfav_sum : (∑ j ∈ gaussianUnfavSet ν μ,
      ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal -
        (diffEntropy (gaussianReal 0 (ν j).toNNReal)).toReal)) ≤
      ∑ j ∈ gaussianUnfavSet ν μ, subchannelCommonRateNats (ν j) (α_vec j * p₁ j) 0 (p₂ j) :=
    Finset.sum_le_sum fun j hj ↦ by
      have := isProbabilityMeasure_sumLaw (μQX₂ j) (κ₁ j)
      rw [hα_unfav j hj, one_mul]
      exact converse_unfav_subchannel_bound (memLp_id_sumLaw (hX₁ j) (hX₂ j)) (hp₁_nn j) (hp₂_nn j)
        (hν j) (variance_sumLaw_le_unfav (hX₁ j) (hX₂ j) (hp₁ j) (hp₂ j))
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hc1 : (∑ j ∈ gaussianFavSet ν μ,
      gaussianSubchannelCommonRate (ν j) (superpositionPowerAlloc α_vec p₁ p₂ j).1
        (superpositionPowerAlloc α_vec p₁ p₂ j).2.1 (superpositionPowerAlloc α_vec p₁ p₂ j).2.2) *
      Real.log 2 =
      ∑ j ∈ gaussianFavSet ν μ,
        subchannelCommonRateNats (ν j) (α_vec j * p₁ j) ((1 - α_vec j) * p₁ j) (p₂ j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [superpositionPowerAlloc, gaussianSubchannelCommonRate_eq_div_log_two,
        div_mul_cancel₀ _ hlog2]
  have hc2 : (∑ j ∈ gaussianUnfavSet ν μ,
      subchannelCommonRateUnfav (ν j) (superpositionPowerAlloc α_vec p₁ p₂ j).1
        (superpositionPowerAlloc α_vec p₁ p₂ j).2.2) * Real.log 2 =
      ∑ j ∈ gaussianUnfavSet ν μ, subchannelCommonRateNats (ν j) (α_vec j * p₁ j) 0 (p₂ j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← gaussianSubchannelCommonRate_zero_b]
    simp [superpositionPowerAlloc, gaussianSubchannelCommonRate_eq_div_log_two,
      div_mul_cancel₀ _ hlog2]
  have hs : γ₁ * totalConfRate ν μ (superpositionPowerAlloc α_vec p₁ p₂) * Real.log 2 =
      ∑ j ∈ gaussianFavSet ν μ,
        γ₁ * subchannelConfRateNats (ν j) (μ j) ((1 - α_vec j) * p₁ j) := by
    rw [totalConfRate, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [superpositionPowerAlloc, subchannelConfRate_eq_div_log_two]
    rw [mul_assoc, div_mul_cancel₀ _ hlog2]
  rw [totalCommonRate, add_mul, add_mul, hc1, hc2, hs, add_right_comm, ← Finset.sum_add_distrib]
  exact add_le_add hfav_sum hunfav_sum

/-- **Theorem 3 Coupled Gaussian Achievability (Eq. 13, Appendix C Eq. 68)**: for any
power allocation `p ∈ P(P₁, P₂)` and positive destination noise variances `ν_j > 0`, the explicit
coupled Gaussian superposition laws `(gaussianSuperpositionQX₂, gaussianSuperpositionKernel)` form
valid `L²` probability/Markov-kernel pairs satisfying both average power constraints and achieving
the exact Theorem 3 common and confidential rates. -/
theorem theorem3_parallel_gaussian_achievability {L : ℕ} {ν μ : Fin L → ℝ} {P₁ P₂ : ℝ}
    (hν : ∀ j, 0 < ν j) {p : Fin L → ℝ × ℝ × ℝ} (hp : p ∈ gaussianPowerSet ν μ P₁ P₂) :
    let μQX₂ : Fin L → Measure (ℝ × ℝ) := fun j ↦ gaussianSuperpositionQX₂ (p j).2.2
    let κ₁ : Fin L → Kernel (ℝ × ℝ) ℝ := fun j ↦ gaussianSuperpositionKernel (p j).1 (p j).2.1
    (∀ j, IsProbabilityMeasure (μQX₂ j)) ∧
      (∀ j, IsMarkovKernel (κ₁ j)) ∧
      (∀ j, MemLp (fun z : (ℝ × ℝ) × ℝ ↦ z.2) 2 (jointLaw (μQX₂ j) (κ₁ j))) ∧
      (∀ j, MemLp (fun w : ℝ × ℝ ↦ w.2) 2 (μQX₂ j)) ∧
      (∑ j : Fin L, ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ j w)) ∂(μQX₂ j)) ≤ P₁ ∧
      (∑ j : Fin L, ∫ w, w.2 ^ 2 ∂(μQX₂ j)) ≤ P₂ ∧
      ((∑ j ∈ gaussianFavSet ν μ,
          ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal -
            condDiffEntropy (μQX₂ j) (κ₁ j) (ν j)) / Real.log 2) +
        (∑ j ∈ gaussianUnfavSet ν μ,
          ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal -
            (diffEntropy (gaussianReal 0 (ν j).toNNReal)).toReal) / Real.log 2) =
        totalCommonRate ν μ p) ∧
      (∑ j ∈ gaussianFavSet ν μ,
          ((condDiffEntropy (μQX₂ j) (κ₁ j) (ν j) -
              (diffEntropy (gaussianReal 0 (ν j).toNNReal)).toReal) -
            (condDiffEntropy (μQX₂ j) (κ₁ j) (μ j) -
              (diffEntropy (gaussianReal 0 (μ j).toNNReal)).toReal)) / Real.log 2 =
        totalConfRate ν μ p) := by
  intro μQX₂ κ₁
  refine ⟨fun j ↦ isProbabilityMeasure_gaussianSuperpositionQX₂ (p j).2.2,
    fun j ↦ isMarkovKernel_gaussianSuperpositionKernel (p j).1 (p j).2.1,
    fun j ↦ memLp_snd_jointLaw_gaussianSuperposition (hp.1 j).1 (hp.1 j).2.1 (p j).2.2,
    fun j ↦ memLp_snd_gaussianSuperpositionQX₂ (p j).2.2, ?_, ?_, ?_, ?_⟩
  · exact (Finset.sum_congr rfl fun j _ ↦
      gaussianSuperpositionKernel_second_moment (hp.1 j).1 (hp.1 j).2.1 (p j).2.2).trans_le hp.2.2.1
  · exact (Finset.sum_congr rfl fun j _ ↦
      gaussianSuperpositionQX₂_second_moment (hp.1 j).2.2).trans_le hp.2.2.2
  · rw [totalCommonRate_def]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sumLaw_gaussianSuperposition (hp.1 j).1 (hp.1 j).2.1 (hp.1 j).2.2,
        condDiffEntropy_gaussianSuperposition (p j).1 (hp.1 j).2.1 (hν j) (p j).2.2,
        gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add (by
          have := (hp.1 j).1; have := (hp.1 j).2.1; have := (hp.1 j).2.2; positivity) (hν j).le,
        ← toReal_diffEntropy_gaussianReal 0 (by linarith [(hp.1 j).2.1, hν j])]
      exact achievability_common_rate_from_diffEntropy 0 (hp.1 j).1 (hp.1 j).2.1 (hp.1 j).2.2 (hν j)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sumLaw_gaussianSuperposition (hp.1 j).1 (hp.1 j).2.1 (hp.1 j).2.2, hp.2.1 j hj, add_zero,
        gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add (by
          have := (hp.1 j).1; have := (hp.1 j).2.2; positivity) (hν j).le,
        ← gaussianSubchannelCommonRate_zero_b]
      simpa using achievability_common_rate_from_diffEntropy 0 (hp.1 j).1 le_rfl (hp.1 j).2.2 (hν j)
  · rw [totalConfRate_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hμ : 0 < μ j := (hν j).trans (mem_gaussianFavSet.mp hj)
    rw [condDiffEntropy_gaussianSuperposition (p j).1 (hp.1 j).2.1 (hν j) (p j).2.2,
      condDiffEntropy_gaussianSuperposition (p j).1 (hp.1 j).2.1 hμ (p j).2.2,
      ← toReal_diffEntropy_gaussianReal 0 (by linarith [(hp.1 j).2.1, hν j]),
      ← toReal_diffEntropy_gaussianReal 0 (by linarith [(hp.1 j).2.1, hμ])]
    exact achievability_conf_rate_from_diffEntropy 0 (hp.1 j).2.1 (hν j) hμ

/-- **Non-vacuity witness for Theorem 3**: on a concrete 2-subchannel parallel Gaussian CMAC
(`ν = ![1, 5]`, `μ = ![5, 1]`, `P₁ = 3`, `P₂ = 2`, `γ₁ = 2`) with coupled Gaussian superposition
inputs at `p = ![(1, 1, 1), (1, 0, 1)]`, all hypotheses of `theorem3_parallel_gaussian_converse`
are satisfied, both favorable and unfavorable subchannels are active, and strictly positive common
and confidential rates are achieved. -/
theorem exists_theorem3_coupled_witness :
    let ν : Fin 2 → ℝ := ![1, 5]
    let μ : Fin 2 → ℝ := ![5, 1]
    let p : Fin 2 → ℝ × ℝ × ℝ := ![(1, 1, 1), (1, 0, 1)]
    let μQX₂ : Fin 2 → Measure (ℝ × ℝ) := fun j ↦ gaussianSuperpositionQX₂ (p j).2.2
    let κ₁ : Fin 2 → Kernel (ℝ × ℝ) ℝ := fun j ↦ gaussianSuperpositionKernel (p j).1 (p j).2.1
    (0 : Fin 2) ∈ gaussianFavSet ν μ ∧ (1 : Fin 2) ∈ gaussianUnfavSet ν μ ∧
      p ∈ gaussianPowerSet ν μ 3 2 ∧
      0 < totalCommonRate ν μ p ∧ 0 < totalConfRate ν μ p ∧
      ∃ q ∈ gaussianPowerSet ν μ 3 2,
        (∑ j ∈ gaussianFavSet ν μ,
            ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal +
              (2 - 1) * condDiffEntropy (μQX₂ j) (κ₁ j) (ν j) -
              2 * condDiffEntropy (μQX₂ j) (κ₁ j) (μ j) +
              (2 / 2) * Real.log (μ j / ν j))) +
          (∑ j ∈ gaussianUnfavSet ν μ,
            ((diffEntropy (sumLaw (μQX₂ j) (κ₁ j) ∗ gaussianReal 0 (ν j).toNNReal)).toReal -
              (diffEntropy (gaussianReal 0 (ν j).toNNReal)).toReal)) ≤
          (totalCommonRate ν μ q + 2 * totalConfRate ν μ q) * Real.log 2 := by
  intro ν μ p μQX₂ κ₁
  have h0 : (0 : Fin 2) ∈ gaussianFavSet ν μ := by simp [ν, μ]
  have h1 : (1 : Fin 2) ∈ gaussianUnfavSet ν μ := by simp [ν, μ]
  have hν : ∀ j : Fin 2, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hp : p ∈ gaussianPowerSet ν μ 3 2 := ⟨fun j ↦ by fin_cases j <;> norm_num [p],
    fun j hj ↦ by fin_cases j <;> simp [p, ν, μ] at hj ⊢,
    by simp [Fin.sum_univ_two, p]; norm_num, by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hcomm_pos : 0 < totalCommonRate ν μ p := by
    rw [totalCommonRate_eq_sum_univ hp.2.1, Fin.sum_univ_two]
    have hc0 : 0 < gaussianSubchannelCommonRate (ν 0) (p 0).1 (p 0).2.1 (p 0).2.2 := by
      simp only [ν, p, Matrix.cons_val_zero, gaussianSubchannelCommonRate_eq_div_log_two,
        subchannelCommonRateNats]
      exact div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num)))
        (Real.log_pos one_lt_two)
    linarith [gaussianSubchannelCommonRate_nonneg (hν 1) (hp.1 1).1 (hp.1 1).2.1 (hp.1 1).2.2]
  have hconf_pos : 0 < totalConfRate ν μ p := by
    rw [totalConfRate_def, show gaussianFavSet ν μ = {0} by ext j; fin_cases j <;> simp [ν, μ],
      Finset.sum_singleton]
    simp only [ν, μ, p, Matrix.cons_val_zero, subchannelConfRate_eq_div_log_two,
      subchannelConfRateNats]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr (Real.log_lt_log (by norm_num)
      (by norm_num)))) (Real.log_pos one_lt_two)
  have : ∀ j, IsProbabilityMeasure (μQX₂ j) := fun j ↦
    isProbabilityMeasure_gaussianSuperpositionQX₂ (p j).2.2
  have : ∀ j, IsMarkovKernel (κ₁ j) := fun j ↦
    isMarkovKernel_gaussianSuperpositionKernel (p j).1 (p j).2.1
  exact ⟨h0, h1, hp, hcomm_pos, hconf_pos, theorem3_parallel_gaussian_converse (μ := μ)
    (p₁ := fun j ↦ (p j).1 + (p j).2.1) (p₂ := fun j ↦ (p j).2.2) (P₁ := 3) (P₂ := 2) (γ₁ := 2)
    μQX₂ κ₁
    (fun j ↦ memLp_snd_jointLaw_gaussianSuperposition (hp.1 j).1 (hp.1 j).2.1 (p j).2.2)
    (fun j ↦ memLp_snd_gaussianSuperpositionQX₂ (p j).2.2) (by norm_num) hν
    (fun j ↦ (gaussianSuperpositionKernel_second_moment (hp.1 j).1 (hp.1 j).2.1 (p j).2.2).le)
    (fun j ↦ (gaussianSuperpositionQX₂_second_moment (hp.1 j).2.2).le) hp.2.2.1 hp.2.2.2
    (fun j _ ↦ integrable_diffEntropy_gaussianSuperposition (p j).1 (hp.1 j).2.1 (hν j) (p j).2.2)
    (fun j hj ↦ integrable_diffEntropy_gaussianSuperposition (p j).1 (hp.1 j).2.1
      ((hν j).trans (mem_gaussianFavSet.mp hj)) (p j).2.2)⟩

/-! ### Section V: Asynchronous Parallel Gaussian Secrecy Rate Region & `L = 10` Benchmark -/

/-- Asynchronous single-subchannel common rate bound in bits (Eq. 37). -/
noncomputable def asyncSubchannelCommonRate (ν_j a_j b_j p₂_j : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (a_j + p₂_j) / (b_j + ν_j))
/-- Asynchronous single-subchannel common rate bound on `j ∈ Aᶜ` (`b_j = 0`, Eq. 37). -/
noncomputable def asyncSubchannelCommonRateUnfav (ν_j a_j p₂_j : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (a_j + p₂_j) / ν_j)
@[simp] theorem asyncSubchannelCommonRate_zero_b (ν_j a_j p₂_j : ℝ) :
    asyncSubchannelCommonRate ν_j a_j 0 p₂_j = asyncSubchannelCommonRateUnfav ν_j a_j p₂_j := by
  simp [asyncSubchannelCommonRate, asyncSubchannelCommonRateUnfav]
/-- Total asynchronous common rate bound across `j ∈ A` and `j ∈ Aᶜ` (Eq. 37). -/
noncomputable def asyncTotalCommonRate {L : ℕ} (ν μ : Fin L → ℝ) (p : Fin L → ℝ × ℝ × ℝ) : ℝ :=
  (∑ j ∈ gaussianFavSet ν μ, asyncSubchannelCommonRate (ν j) (p j).1 (p j).2.1 (p j).2.2) +
    (∑ j ∈ gaussianUnfavSet ν μ, asyncSubchannelCommonRateUnfav (ν j) (p j).1 (p j).2.2)
theorem asyncTotalCommonRate_eq_sum_univ {L : ℕ} {ν μ : Fin L → ℝ} {p : Fin L → ℝ × ℝ × ℝ}
    (hb : ∀ j ∈ gaussianUnfavSet ν μ, (p j).2.1 = 0) :
    asyncTotalCommonRate ν μ p =
      ∑ j : Fin L, asyncSubchannelCommonRate (ν j) (p j).1 (p j).2.1 (p j).2.2 := by
  rw [asyncTotalCommonRate, ← sum_fav_add_sum_unfav ν μ]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [hb j hj, asyncSubchannelCommonRate_zero_b])
/-- **Asynchronous Parallel Gaussian Secrecy Rate Region** `R_s^[G]` (Section V, Eq. 37). -/
def asyncGaussianSecrecyRegion {L : ℕ} (ν μ : Fin L → ℝ) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  {R | ∃ p ∈ gaussianPowerSet ν μ P₁ P₂,
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.2 ≤ totalConfRate ν μ p ∧ R.1 ≤ asyncTotalCommonRate ν μ p}
theorem asyncSubchannelCommonRate_le_subchannelCommonRate {ν_j a_j b_j p₂_j : ℝ}
    (hν : 0 < ν_j) (ha : 0 ≤ a_j) (hb : 0 ≤ b_j) (hp₂ : 0 ≤ p₂_j) :
    asyncSubchannelCommonRate ν_j a_j b_j p₂_j ≤ gaussianSubchannelCommonRate ν_j a_j b_j p₂_j := by
  have hbn : 0 < b_j + ν_j := by linarith
  refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by positivity) ?_)
    (by positivity)
  linarith [div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (a_j * p₂_j)] :
    a_j + p₂_j ≤ a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) hbn.le]
theorem asyncSubchannelCommonRate_lt_subchannelCommonRate {ν_j a_j b_j p₂_j : ℝ}
    (hν : 0 < ν_j) (ha : 0 < a_j) (hb : 0 ≤ b_j) (hp₂ : 0 < p₂_j) :
    asyncSubchannelCommonRate ν_j a_j b_j p₂_j < gaussianSubchannelCommonRate ν_j a_j b_j p₂_j := by
  have hbn : 0 < b_j + ν_j := by linarith
  have hlt : a_j + p₂_j < a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) := by
    linarith [Real.sqrt_pos.mpr (mul_pos ha hp₂)]
  refine mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff one_lt_two (by positivity)
    (by positivity)).mpr ?_) (by positivity)
  linarith [(div_lt_div_iff_of_pos_right hbn).mpr hlt]
theorem asyncTotalCommonRate_le_totalCommonRate {L : ℕ} {ν μ : Fin L → ℝ} {P₁ P₂ : ℝ}
    (hν : ∀ j, 0 < ν j) {p : Fin L → ℝ × ℝ × ℝ} (hp : p ∈ gaussianPowerSet ν μ P₁ P₂) :
    asyncTotalCommonRate ν μ p ≤ totalCommonRate ν μ p := by
  rw [asyncTotalCommonRate_eq_sum_univ hp.2.1, totalCommonRate_eq_sum_univ hp.2.1]
  exact Finset.sum_le_sum fun j _ ↦
    asyncSubchannelCommonRate_le_subchannelCommonRate (hν j) (hp.1 j).1 (hp.1 j).2.1 (hp.1 j).2.2
/-- **Coherent-Combining Rate Gain** (Section V, lines 775–779): whenever `a_{j₀} > 0` and
`p_{2,j₀} > 0` on at least one subchannel `j₀`, synchronous coherent combining achieves a strictly
larger common message rate than asynchronous transmission. -/
theorem asyncTotalCommonRate_lt_totalCommonRate {L : ℕ} {ν μ : Fin L → ℝ} {P₁ P₂ : ℝ}
    (hν : ∀ j, 0 < ν j) {p : Fin L → ℝ × ℝ × ℝ} (hp : p ∈ gaussianPowerSet ν μ P₁ P₂)
    {j₀ : Fin L} (ha₀ : 0 < (p j₀).1) (hp₂₀ : 0 < (p j₀).2.2) :
    asyncTotalCommonRate ν μ p < totalCommonRate ν μ p := by
  rw [asyncTotalCommonRate_eq_sum_univ hp.2.1, totalCommonRate_eq_sum_univ hp.2.1]
  exact Finset.sum_lt_sum
    (fun j _ ↦ asyncSubchannelCommonRate_le_subchannelCommonRate (hν j) (hp.1 j).1 (hp.1 j).2.1
      (hp.1 j).2.2)
    ⟨j₀, Finset.mem_univ j₀,
      asyncSubchannelCommonRate_lt_subchannelCommonRate (hν j₀) ha₀ (hp.1 j₀).2.1 hp₂₀⟩
/-- The asynchronous secrecy rate region `R_s^[G]` is a subset of the synchronous secrecy capacity
region `C_s^[G]` (Section V, Fig. 3). -/
theorem asyncGaussianSecrecyRegion_subset_gaussianSecrecyCapacityRegion {L : ℕ}
    {ν μ : Fin L → ℝ} {P₁ P₂ : ℝ} (hν : ∀ j, 0 < ν j) :
    asyncGaussianSecrecyRegion ν μ P₁ P₂ ⊆ gaussianSecrecyCapacityRegion ν μ P₁ P₂ := by
  rintro ⟨R₀, R₁⟩ ⟨p, hp, hR₀, hR₁, hconf, hcomm⟩
  exact ⟨p, hp, hR₀, hR₁, hconf, hcomm.trans (asyncTotalCommonRate_le_totalCommonRate hν hp)⟩
/-- Destination noise variance vector `ν = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]` for the `L = 10`
benchmark parallel Gaussian CMAC-CM (Section V, line 743). -/
def benchmarkNu : Fin 10 → ℝ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
/-- User-2 noise variance vector `μ = [5, 3, 4, 9, 1, 10, 8, 7, 2, 6]` for the `L = 10`
benchmark parallel Gaussian CMAC-CM (Section V, line 744). -/
def benchmarkMu : Fin 10 → ℝ := ![5, 3, 4, 9, 1, 10, 8, 7, 2, 6]
theorem benchmarkNu_pos (j : Fin 10) : 0 < benchmarkNu j := by fin_cases j <;> simp [benchmarkNu]
theorem benchmarkMu_pos (j : Fin 10) : 0 < benchmarkMu j := by fin_cases j <;> simp [benchmarkMu]
/-- Exact favorable subchannel index set `A = {0, 1, 2, 3, 5, 6}` (0-indexed `Fin 10`, corresponding
to 1-indexed subchannels `{1, 2, 3, 4, 6, 7}`) for the `L = 10` benchmark channel. -/
theorem gaussianFavSet_benchmark :
    gaussianFavSet benchmarkNu benchmarkMu = {0, 1, 2, 3, 5, 6} := by
  ext j; fin_cases j <;> simp [benchmarkNu, benchmarkMu] <;> norm_num
/-- Exact unfavorable subchannel index set `Aᶜ = {4, 7, 8, 9}` (0-indexed `Fin 10`, corresponding
to 1-indexed subchannels `{5, 8, 9, 10}`) for the `L = 10` benchmark channel. -/
theorem gaussianUnfavSet_benchmark :
    gaussianUnfavSet benchmarkNu benchmarkMu = {4, 7, 8, 9} := by
  ext j; fin_cases j <;> simp [benchmarkNu, benchmarkMu] <;> norm_num

end Papers.arxiv_0910_4613
