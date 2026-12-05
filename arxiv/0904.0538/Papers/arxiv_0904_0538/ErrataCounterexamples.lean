module

public import Papers.arxiv_0904_0538.AppendixKernel
public import Papers.arxiv_0904_0538.MultiIndexSLLN
public import Papers.arxiv_0904_0538.WeakLaw

import PaperLib.Probability.Independence.IIDSample
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Witness Constructions and Statement-Discrepancy Counterexamples

Concrete probability-space witnesses and analytical evaluations accompanying Allan Gut and Ulrich
Stadtmüller, *Cesàro summation for random fields* (`arXiv:0904.0538v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-0904.0538».exists_infinite_mean_feller_weakLaw2D_witness`
* `Papers.«arxiv-0904.0538».exists_const_array_ankame_weight_not_tendsto`
* `Papers.«arxiv-0904.0538».exists_iid_bounded_unnormalized_complete_series_not_summable_1D`,
  `Papers.«arxiv-0904.0538».exists_iid_bounded_unnormalized_complete_series_not_summable_2D`
* `Papers.«arxiv-0904.0538».exists_iid_dim3_logPlus_pow_inside_not_slln`
* `Papers.«arxiv-0904.0538».unweightedTruncMean2D`,
  `Papers.«arxiv-0904.0538».exists_iid_feller_unweighted_truncMean_not_tendsto_prob_zero`
* `Papers.«arxiv-0904.0538».appendix_dreic_discrepancy_gt_half`,
  `Papers.«arxiv-0904.0538».appendix_dreic_discrepancy_lt_half`

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`):
* Remark 3.1 (Section 3, lines 459–464): `exists_infinite_mean_feller_weakLaw2D_witness` constructs
  a non-degenerate symmetric i.i.d. field with infinite first absolute moment satisfying
  $n P(|X_0| > n) \to 0$ and the two-parameter Cesàro weak law for all $0 < \alpha, \beta \le 1$.

## Formalization notes

* **Definition 1.1 (`\label{ceskonv2}`, line 336)**: `exists_const_array_ankame_weight_not_tendsto`
  shows that for the constant unit array at $\alpha = 1 / 2, \beta = 1$, replacing
  $A_{m - k}^{\alpha - 1}$ with $A_{n - k}^{\alpha - 1}$ fails to preserve the limit $1$ even on
  $m \le n$.
* **Theorems 1.2 (line 316) and 4.1 (`\label{thmc}`, line 566)**:
  `exists_iid_bounded_unnormalized_complete_series_not_summable_1D` and
  `exists_iid_bounded_unnormalized_complete_series_not_summable_2D` show that for a bounded
  non-degenerate i.i.d. sequence/field with mean $\mu = 2$, subtracting $\mu$ without scaling by
  $A_n^\alpha$ (resp. $A_m^\alpha A_n^\beta$) yields a non-summable tail-probability series for all
  $0 < \alpha \le 1$ (resp. $0 < \alpha, \beta \le 1$).
* **Theorem 1.3 (`\label{thmzwei}`, lines 346 & 350)**:
  `exists_iid_dim3_logPlus_pow_inside_not_slln` constructs a symmetric i.i.d. field on
  $\mathbb{Z}_+^3$ ($d = 3, r = 1$) satisfying $\mathbb{E}[|X_0| \log^+(|X_0|^2)] < \infty$ and
  $\mathbb{E}[X_0] = 0$ while $\mathbb{E}[|X_0| (\log^+ |X_0|)^2] = \infty$, so the rectangular
  strong law fails almost surely under the inside-power parenthesization.
* **Theorem 3.1 (`\label{thmprob}`, line 437 vs. Eq. `(3.5)`, line 483)**:
  `unweightedTruncMean2D` and `exists_iid_feller_unweighted_truncMean_not_tendsto_prob_zero` show
  that at $\alpha = \beta = 1 / 2$, the unweighted-centered difference
  `cesaroMean2D (1 / 2) (1 / 2) X m n - unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ m n` fails to
  converge to $0$ in probability even when $n P(|X_0| > n) \to 0$ (while the weight-adjusted
  difference with `cesaroTruncMean2D` converges to $0$ in probability).
* **Appendix `(A.4)` (`\label{dreic}`, lines 818, 821, 828)**:
  `appendix_dreic_discrepancy_gt_half` and `appendix_dreic_discrepancy_lt_half` record concrete
  interval-integral evaluations illustrating the prefactor and Jacobian-exponent notes in `(A.4)`.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Dyadic Heavy-Tailed Probability Mass Function Family -/

private noncomputable def dyadicTailSeq (θ : ℝ) (j : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ j * ((j : ℝ) + 1) ^ θ)

private noncomputable def dyadicStepProb (θ : ℝ) (j : ℕ) : ℝ :=
  dyadicTailSeq θ j - dyadicTailSeq θ (j + 1)

private noncomputable def dyadicSymmVal (z : ℕ × Bool) : ℝ :=
  if z.2 then (2 : ℝ) ^ z.1 else -((2 : ℝ) ^ z.1)

private lemma dyadicTailSeq_zero (θ : ℝ) : dyadicTailSeq θ 0 = 1 := by
  simp [dyadicTailSeq]

private lemma dyadicTailSeq_pos (θ : ℝ) (j : ℕ) : 0 < dyadicTailSeq θ j := by
  rw [dyadicTailSeq]
  exact div_pos zero_lt_one (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) θ))

private lemma dyadicTailSeq_le_inv_two_pow {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    dyadicTailSeq θ j ≤ (1 / 2 : ℝ) ^ j := by
  rw [dyadicTailSeq, one_div_pow]
  have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ θ :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) hθ
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) h1)

private lemma tendsto_dyadicTailSeq_zero {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (dyadicTailSeq θ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    (fun j ↦ (dyadicTailSeq_pos θ j).le) (dyadicTailSeq_le_inv_two_pow hθ)

private lemma dyadicTailSeq_succ_le_half {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    dyadicTailSeq θ (j + 1) ≤ (1 / 2 : ℝ) * dyadicTailSeq θ j := by
  rw [dyadicTailSeq, dyadicTailSeq, pow_succ]
  have hrpow : ((j : ℝ) + 1) ^ θ ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ θ :=
    Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hθ
  have hden : 2 * ((2 : ℝ) ^ j * ((j : ℝ) + 1) ^ θ) ≤
      (2 : ℝ) ^ j * 2 * (((j + 1 : ℕ) : ℝ) + 1) ^ θ := by
    nlinarith [pow_pos (two_pos (α := ℝ)) j]
  refine (one_div_le_one_div_of_le (mul_pos two_pos (mul_pos (by positivity)
    (Real.rpow_pos_of_pos (by positivity) θ))) hden).trans_eq ?_
  ring

private lemma dyadicStepProb_bounds {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    (1 / 2 : ℝ) * dyadicTailSeq θ j ≤ dyadicStepProb θ j ∧
      dyadicStepProb θ j ≤ dyadicTailSeq θ j :=
  ⟨by rw [dyadicStepProb]; linarith [dyadicTailSeq_succ_le_half hθ j],
    by rw [dyadicStepProb]; linarith [dyadicTailSeq_pos θ (j + 1)]⟩

private lemma dyadicStepProb_pos {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) : 0 < dyadicStepProb θ j :=
  lt_of_lt_of_le (mul_pos (by norm_num) (dyadicTailSeq_pos θ j)) (dyadicStepProb_bounds hθ j).1

private lemma sum_range_dyadicStepProb (θ : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, dyadicStepProb θ j) = 1 - dyadicTailSeq θ N := by
  induction N with
  | zero => simp [dyadicTailSeq_zero]
  | succ N ih => rw [Finset.sum_range_succ, ih, dyadicStepProb]; ring

private lemma hasSum_dyadicStepProb {θ : ℝ} (hθ : 0 ≤ θ) : HasSum (dyadicStepProb θ) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ (dyadicStepProb_pos hθ j).le)]
  simp_rw [sum_range_dyadicStepProb]
  simpa using tendsto_const_nhds.sub (tendsto_dyadicTailSeq_zero hθ)

private lemma tsum_dyadicStepProb_ge {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    (∑' j : ℕ, if m ≤ j then dyadicStepProb θ j else 0) = dyadicTailSeq θ m := by
  have hsum : Summable (dyadicStepProb θ) := (hasSum_dyadicStepProb hθ).summable
  have hite : Summable (fun j : ℕ ↦ if m ≤ j then dyadicStepProb θ j else 0) :=
    hsum.of_nonneg_of_le (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ j])
      (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ j])
  have hlt_sum : Summable (fun j : ℕ ↦ if j < m then dyadicStepProb θ j else 0) :=
    hsum.of_nonneg_of_le (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ j])
      (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ j])
  have hfin : (∑ j ∈ Finset.range m, dyadicStepProb θ j) =
      ∑' j : ℕ, if j < m then dyadicStepProb θ j else 0 := by
    rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦
      ite_eq_right_iff.mpr fun hlt ↦ (hj (Finset.mem_range.mpr hlt)).elim]
    exact Finset.sum_congr rfl fun j hj ↦
      (ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_range.mp hj)).elim).symm
  have hpart : (∑ j ∈ Finset.range m, dyadicStepProb θ j) +
      (∑' j : ℕ, if m ≤ j then dyadicStepProb θ j else 0) = ∑' j : ℕ, dyadicStepProb θ j := by
    rw [hfin, ← hlt_sum.tsum_add hite]
    refine tsum_congr fun j ↦ ?_
    by_cases hjm : j < m
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hjm).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hjm h).elim, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hjm h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (not_lt.mp hjm)).elim, zero_add]
  rw [(hasSum_dyadicStepProb hθ).tsum_eq, sum_range_dyadicStepProb] at hpart
  linarith

private noncomputable def dyadicPosPMF {θ : ℝ} (hθ : 0 ≤ θ) : PMF ℕ :=
  ⟨fun j ↦ ENNReal.ofReal (dyadicStepProb θ j), by
    rw [CompleteLattice.summable.hasSum_iff,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (dyadicStepProb_pos hθ j).le)
        (hasSum_dyadicStepProb hθ).summable,
      (hasSum_dyadicStepProb hθ).tsum_eq, ENNReal.ofReal_one]⟩

@[simp]
private lemma dyadicPosPMF_apply {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    dyadicPosPMF hθ j = ENNReal.ofReal (dyadicStepProb θ j) := by rfl

private lemma dyadicPosPMF_toReal {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    (dyadicPosPMF hθ j).toReal = dyadicStepProb θ j :=
  ENNReal.toReal_ofReal (dyadicStepProb_pos hθ j).le

private noncomputable def dyadicSymmPMF {θ : ℝ} (hθ : 0 ≤ θ) : PMF (ℕ × Bool) :=
  ⟨fun z ↦ ENNReal.ofReal (dyadicStepProb θ z.1 / 2), by
    rw [CompleteLattice.summable.hasSum_iff]
    have hprod : (∑' z : ℕ × Bool, ENNReal.ofReal (dyadicStepProb θ z.1 / 2)) =
        ∑' j : ℕ, ∑ _ : Bool, ENNReal.ofReal (dyadicStepProb θ j / 2) := by
      rw [tsum_prod (f := fun j (_ : Bool) ↦ ENNReal.ofReal (dyadicStepProb θ j / 2))]
      exact tsum_congr fun _ ↦ tsum_fintype _
    have hinner : ∀ j : ℕ, (∑ _ : Bool, ENNReal.ofReal (dyadicStepProb θ j / 2)) =
        ENNReal.ofReal (dyadicStepProb θ j) := fun j ↦ by
      rw [Fintype.sum_bool,
        ← ENNReal.ofReal_add (div_nonneg (dyadicStepProb_pos hθ j).le zero_le_two)
          (div_nonneg (dyadicStepProb_pos hθ j).le zero_le_two), add_halves]
    rw [hprod]; simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (dyadicStepProb_pos hθ j).le)
      (hasSum_dyadicStepProb hθ).summable, (hasSum_dyadicStepProb hθ).tsum_eq, ENNReal.ofReal_one]⟩

@[simp]
private lemma dyadicSymmPMF_apply {θ : ℝ} (hθ : 0 ≤ θ) (z : ℕ × Bool) :
    dyadicSymmPMF hθ z = ENNReal.ofReal (dyadicStepProb θ z.1 / 2) := by rfl

private lemma dyadicSymmPMF_toReal {θ : ℝ} (hθ : 0 ≤ θ) (z : ℕ × Bool) :
    (dyadicSymmPMF hθ z).toReal = dyadicStepProb θ z.1 / 2 :=
  ENNReal.toReal_ofReal (div_nonneg (dyadicStepProb_pos hθ z.1).le zero_le_two)

private lemma integrable_toMeasure_iff_summable {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (f : α → ℝ) :
    Integrable f p.toMeasure ↔ Summable (fun a ↦ (p a).toReal * |f a|) := by
  have hterm : ∀ a : α, (‖f a‖₊ : ℝ≥0∞) * p a = ENNReal.ofReal ((p a).toReal * |f a|) :=
    fun a ↦ by
      have hp_fin : p a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (p.coe_le_one a)
      have hn : ENNReal.ofReal |f a| = (‖f a‖₊ : ℝ≥0∞) := by
        rw [← Real.norm_eq_abs, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp_fin, hn, mul_comm]
  constructor
  · intro hf
    have hlt : (∑' a : α, ENNReal.ofReal ((p a).toReal * |f a|)) < ∞ := by
      have h1 : (∫⁻ a, (‖f a‖₊ : ℝ≥0∞) ∂p.toMeasure) < ∞ := hf.2
      rw [lintegral_countable'] at h1
      simpa only [p.toMeasure_apply_singleton _ MeasurableSet.of_discrete, hterm] using h1
    refine summable_of_sum_le (c := (∑' a : α, ENNReal.ofReal ((p a).toReal * |f a|)).toReal)
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) fun s ↦ ?_
    have hs : ENNReal.ofReal (∑ a ∈ s, (p a).toReal * |f a|) ≤
        ∑' a : α, ENNReal.ofReal ((p a).toReal * |f a|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hs
  · intro hsum
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    change (∫⁻ a, (‖f a‖₊ : ℝ≥0∞) ∂p.toMeasure) < ∞
    rw [lintegral_countable']
    simp_rw [p.toMeasure_apply_singleton _ MeasurableSet.of_discrete, hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      hsum]
    exact ENNReal.ofReal_lt_top

private lemma summable_prod_bool_of_summable {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hsum : Summable g) : Summable (fun z : ℕ × Bool ↦ g z.1) := by
  refine summable_of_sum_le (fun z ↦ hg z.1) (c := 2 * ∑' j, g j) fun s ↦ ?_
  let A : Finset ℕ := s.image Prod.fst
  have hsub : s ⊆ A ×ˢ (Finset.univ : Finset Bool) := fun z hz ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
  calc (∑ z ∈ s, g z.1)
      ≤ ∑ z ∈ A ×ˢ (Finset.univ : Finset Bool), g z.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg z.1
    _ = 2 * ∑ j ∈ A, g j := by
        rw [Finset.sum_product, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.sum_bool]; ring
    _ ≤ 2 * ∑' j, g j :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum A fun j _ ↦ hg j) zero_le_two

private lemma nat_lt_two_pow_iff {n j : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) < (2 : ℝ) ^ j ↔ Nat.log 2 n + 1 ≤ j := by
  have hcast : ((n : ℝ) < (2 : ℝ) ^ j) ↔ n < 2 ^ j := by exact_mod_cast Iff.rfl
  rw [hcast]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hle)⟩
  by_contra hnot
  have hpow : 2 ^ j ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self 2 (by omega))
  omega

private lemma tendsto_feller_tail_dyadicPosPMF {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((dyadicPosPMF hθ.le).toMeasure).real {j : ℕ | (n : ℝ) < (2 : ℝ) ^ j}) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Nat.log 2 n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 ^ b, fun n hn ↦ by
      have hb_pos : 0 < 2 ^ b := pow_pos (by decide : 0 < 2) b
      have h1 := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hn
      omega⟩
  have hlim : Tendsto (fun n : ℕ ↦ (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (-θ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp (tendsto_natCast_atTop_atTop.comp hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  let m : ℕ := Nat.log 2 n + 1
  have hset : {j : ℕ | (n : ℝ) < (2 : ℝ) ^ j} = {j : ℕ | m ≤ j} := by
    ext j; exact nat_lt_two_pow_iff hn
  have hmeas : ((dyadicPosPMF hθ.le).toMeasure).real {j : ℕ | m ≤ j} = dyadicTailSeq θ m := by
    rw [measureReal_def, PMF.toMeasure_apply_eq_tsum]
    have hind : (fun j : ℕ ↦ ({k : ℕ | m ≤ k} : Set ℕ).indicator (dyadicPosPMF hθ.le) j) =
        fun j : ℕ ↦ ENNReal.ofReal (if m ≤ j then dyadicStepProb θ j else 0) := by
      ext j; by_cases hmj : m ≤ j <;> simp [hmj]
    rw [hind, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ.le j])
      ((hasSum_dyadicStepProb hθ.le).summable.of_nonneg_of_le
        (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ.le j])
        (fun j ↦ by split_ifs <;> linarith [dyadicStepProb_pos hθ.le j])),
      tsum_dyadicStepProb_ge hθ.le m, ENNReal.toReal_ofReal (dyadicTailSeq_pos θ m).le]
  rw [hset, hmeas, dyadicTailSeq]
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc (n : ℝ) * (1 / ((2 : ℝ) ^ m * ((m : ℝ) + 1) ^ θ))
      ≤ (2 : ℝ) ^ m * (1 / ((2 : ℝ) ^ m * ((m : ℝ) + 1) ^ θ)) :=
        mul_le_mul_of_nonneg_right hn_lt (by positivity)
    _ = (((m : ℝ) + 1) ^ (-θ)) := by rw [Real.rpow_neg (by positivity), inv_eq_one_div]; field_simp
    _ ≤ ((m : ℝ) ^ (-θ)) := Real.rpow_le_rpow_of_nonpos
        (by exact_mod_cast Nat.succ_pos (Nat.log 2 n)) (by linarith) (by linarith)

private lemma abs_dyadicSymmVal (z : ℕ × Bool) : |dyadicSymmVal z| = (2 : ℝ) ^ z.1 := by
  rw [dyadicSymmVal]; cases z.2 <;> simp [abs_of_pos (pow_pos (two_pos (α := ℝ)) z.1)]

private lemma map_fst_dyadicSymmPMF {θ : ℝ} (hθ : 0 ≤ θ) :
    ((dyadicSymmPMF hθ).toMeasure).map Prod.fst = (dyadicPosPMF hθ).toMeasure := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hs, PMF.toMeasure_apply_eq_tsum,
    PMF.toMeasure_apply_eq_tsum]
  have hprod : (∑' z : ℕ × Bool, (Prod.fst ⁻¹' s).indicator (dyadicSymmPMF hθ) z) =
      ∑' j : ℕ, ∑ b : Bool, (Prod.fst ⁻¹' s).indicator (dyadicSymmPMF hθ) (j, b) := by
    rw [tsum_prod (f := fun j b ↦ (Prod.fst ⁻¹' s).indicator (dyadicSymmPMF hθ) (j, b))]
    exact tsum_congr fun _ ↦ tsum_fintype _
  rw [hprod]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j ∈ s
  · have hmem : ∀ b : Bool, (j, b) ∈ Prod.fst ⁻¹' s := fun _ ↦ hj
    rw [Fintype.sum_bool, Set.indicator_of_mem (hmem true), Set.indicator_of_mem (hmem false),
      Set.indicator_of_mem hj, dyadicSymmPMF_apply, dyadicSymmPMF_apply, dyadicPosPMF_apply,
      ← ENNReal.ofReal_add (div_nonneg (dyadicStepProb_pos hθ j).le zero_le_two)
        (div_nonneg (dyadicStepProb_pos hθ j).le zero_le_two), add_halves]
  · simp [hj]

private lemma map_neg_dyadicSymmVal {θ : ℝ} (hθ : 0 ≤ θ) :
    ((dyadicSymmPMF hθ).toMeasure).map dyadicSymmVal =
      ((dyadicSymmPMF hθ).toMeasure).map (-dyadicSymmVal) := by
  let flip : ℕ × Bool ≃ ℕ × Bool :=
    { toFun := fun z ↦ (z.1, !z.2)
      invFun := fun z ↦ (z.1, !z.2)
      left_inv := fun ⟨_, b⟩ ↦ by simp
      right_inv := fun ⟨_, b⟩ ↦ by simp }
  have hpres : ((dyadicSymmPMF hθ).toMeasure).map flip = (dyadicSymmPMF hθ).toMeasure := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete hs, PMF.toMeasure_apply_eq_tsum,
      PMF.toMeasure_apply_eq_tsum, ← flip.tsum_eq (fun w ↦ s.indicator (dyadicSymmPMF hθ) w)]
    refine tsum_congr fun z ↦ ?_
    by_cases hz : flip z ∈ s
    · rw [Set.indicator_of_mem (show z ∈ flip ⁻¹' s from hz), Set.indicator_of_mem hz]; rfl
    · rw [Set.indicator_of_notMem (show z ∉ flip ⁻¹' s from hz), Set.indicator_of_notMem hz]
  have hcomp : (-dyadicSymmVal) = dyadicSymmVal ∘ flip := by
    ext ⟨j, b⟩; cases b <;> simp [flip, dyadicSymmVal]
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpres]

private lemma eq_of_ae_eq_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} {a c : ℝ} (hc : X₀ =ᵐ[P] fun _ ↦ c) (ha : P {ω | X₀ ω = a} ≠ 0) :
    a = c := by
  have hdiff : P ({ω | X₀ ω = a} \ {ω | X₀ ω = c}) = 0 :=
    measure_mono_null (fun ω (hω : X₀ ω = a ∧ X₀ ω ≠ c) ↦ hω.2) (ae_iff.mp hc)
  have hpos : P ({ω | X₀ ω = a} ∩ {ω | X₀ ω = c}) ≠ 0 := fun hzero ↦ ha <|
    nonpos_iff_eq_zero.mp <| (measure_le_inter_add_sdiff P _ _).trans_eq <| by
      rw [hzero, hdiff, zero_add]
  obtain ⟨_, h1, h2⟩ := nonempty_of_measure_ne_zero hpos
  exact h1.symm.trans h2

private lemma not_ae_eq_const_of_two_values {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} {a b : ℝ} (hab : a ≠ b) (ha : P {ω | X₀ ω = a} ≠ 0)
    (hb : P {ω | X₀ ω = b} ≠ 0) (c : ℝ) : ¬ (X₀ =ᵐ[P] fun _ ↦ c) :=
  fun hc ↦ hab ((eq_of_ae_eq_const hc ha).trans (eq_of_ae_eq_const hc hb).symm)

private lemma dyadicSymmIID_exists (ι : Type) [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ι → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        iIndepFun X P ∧ (∀ i : ι, IdentDistrib (X i) X₀ P P) ∧
        P.map X₀ = P.map (-X₀) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0) ∧
        ∀ g : ℝ → ℝ, Measurable g →
          (Integrable (fun ω ↦ g (X₀ ω)) P ↔
            Summable (fun z : ℕ × Bool ↦ (dyadicStepProb θ z.1 / 2) * |g (dyadicSymmVal z)|)) := by
  let i₀ : ι := Classical.arbitrary ι
  let p := dyadicSymmPMF hθ.le
  let Ω : Type := ι → ℕ × Bool
  let P₀ : Measure Ω := Measure.infinitePi (Function.const ι p.toMeasure)
  let X : ι → Ω → ℝ := fun i ω ↦ dyadicSymmVal (ω i)
  let X₀ : Ω → ℝ := X i₀
  have hBase : IsIIDSample (fun (i : ι) (ω : Ω) ↦ ω i) p.toMeasure P₀ :=
    isIIDSample_eval_infinitePi p.toMeasure
  have hIID : IsIIDSample (fun (i : ι) ↦ dyadicSymmVal ∘ fun (ω : Ω) ↦ ω i)
      (p.toMeasure.map dyadicSymmVal) P₀ :=
    hBase.comp_measurable Measurable.of_discrete
  have hmap0 : P₀.map (fun ω : Ω ↦ ω i₀) = p.toMeasure := hBase.map_eq i₀
  have hpos : ∀ (b : Bool) (v : ℝ), dyadicSymmVal (0, b) = v →
      P₀ {ω | X₀ ω = v} ≠ 0 := fun b v hv ↦ by
    have heq : {ω : Ω | X₀ ω = v} = (fun ω ↦ ω i₀) ⁻¹' (dyadicSymmVal ⁻¹' {v}) := rfl
    rw [heq, ← Measure.map_apply (hBase.measurable i₀) MeasurableSet.of_discrete, hmap0]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hv)))
    rw [PMF.toMeasure_apply_singleton p (0, b) MeasurableSet.of_discrete, dyadicSymmPMF_apply]
    exact ENNReal.ofReal_pos.mpr (half_pos (dyadicStepProb_pos hθ.le 0))
  have hsymm : P₀.map X₀ = P₀.map (-X₀) := by
    have h1 : P₀.map X₀ = p.toMeasure.map dyadicSymmVal := by
      rw [← hmap0, Measure.map_map Measurable.of_discrete (hBase.measurable i₀)]; rfl
    have h2 : P₀.map (-X₀) = p.toMeasure.map (-dyadicSymmVal) := by
      rw [← hmap0, Measure.map_map Measurable.of_discrete (hBase.measurable i₀)]; rfl
    rw [h1, h2, map_neg_dyadicSymmVal hθ.le]
  have htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P₀.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0) := by
    refine (tendsto_feller_tail_dyadicPosPMF hθ).congr fun n ↦ ?_
    congr 1
    have heq_set : {ω : Ω | (n : ℝ) < |X₀ ω|} =
        ((Prod.fst ∘ fun ω : Ω ↦ ω i₀) ⁻¹' {j : ℕ | (n : ℝ) < (2 : ℝ) ^ j}) := by
      ext ω
      change (n : ℝ) < |dyadicSymmVal (ω i₀)| ↔ (n : ℝ) < (2 : ℝ) ^ (ω i₀).1
      rw [abs_dyadicSymmVal]
    rw [heq_set, measureReal_def, measureReal_def,
      ← Measure.map_apply (Measurable.of_discrete.comp (hBase.measurable i₀))
        MeasurableSet.of_discrete,
      ← Measure.map_map Measurable.of_discrete (hBase.measurable i₀),
      hmap0, map_fst_dyadicSymmPMF hθ.le]
  refine ⟨Ω, inferInstance, P₀, X, X₀, inferInstance, hIID.isProbabilityMeasure_left,
    not_ae_eq_const_of_two_values (by norm_num) (hpos true 1 (by simp [dyadicSymmVal]))
      (hpos false (-1) (by simp [dyadicSymmVal])),
    hIID.iIndepFun, fun i ↦ hIID.identDistrib i i₀, hsymm, htail, fun g hg ↦ ?_⟩
  have hcomp : (fun ω : Ω ↦ g (X₀ ω)) = (g ∘ dyadicSymmVal) ∘ fun ω ↦ ω i₀ := rfl
  rw [hcomp, ← integrable_map_measure
    (hg.comp Measurable.of_discrete).aestronglyMeasurable (hBase.measurable i₀).aemeasurable,
    hmap0, integrable_toMeasure_iff_summable]
  exact summable_congr fun z ↦ by rw [dyadicSymmPMF_toReal]; rfl

/-! ### 2. Remark 3.1 Infinite-Mean Feller Weak-Law Witness -/

/-- There exist a nontrivial probability space `(Ω, P)` and a non-degenerate symmetric i.i.d.
random field `X : ℕ × ℕ → Ω → ℝ` with generic variable `X₀` such that `X₀` has infinite first
absolute moment (`¬ Integrable X₀ P`), satisfies Feller's tail condition `n P(|X₀| > n) → 0`, and
obeys the two-parameter `(C, α, β)` Cesàro weak law of large numbers for all `0 < α ≤ 1` and
`0 < β ≤ 1`. -/
theorem exists_infinite_mean_feller_weakLaw2D_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ × ℕ → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        iIndepFun X P ∧ (∀ p : ℕ × ℕ, IdentDistrib (X p) X₀ P P) ∧ P.map X₀ = P.map (-X₀) ∧
        ¬ Integrable X₀ P ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0) ∧
        ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε < |cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2|})
            atTop (𝓝 0) := by
  obtain ⟨Ω, _, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, hsymm, htail, hint_iff⟩ :=
    dyadicSymmIID_exists (ℕ × ℕ) zero_lt_one
  refine ⟨Ω, inferInstance, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, hsymm, ?_, htail,
    fun α β hα0 hα1 hβ0 hβ1 ↦
      cesaroMean2D_tendsto_prob_zero_of_symm hα0 hα1 hβ0 hβ1 hident hind hsymm htail⟩
  intro hint
  have hsum_z := (hint_iff id measurable_id).mp hint
  have hinj : Function.Injective (fun j : ℕ ↦ (j, true)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hsum_j := hsum_z.comp_injective hinj
  have hharm : Summable (fun j : ℕ ↦ (1 / 4 : ℝ) * (((j + 1 : ℕ) : ℝ))⁻¹) := by
    refine hsum_j.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [abs_dyadicSymmVal]
    have hlo := (dyadicStepProb_bounds zero_le_one j).1
    have h1 : dyadicTailSeq 1 j * (2 : ℝ) ^ j = (((j + 1 : ℕ) : ℝ))⁻¹ := by
      rw [dyadicTailSeq, Real.rpow_one, Nat.cast_add, Nat.cast_one]; field_simp
    calc (1 / 4 : ℝ) * (((j + 1 : ℕ) : ℝ))⁻¹
        = ((1 / 2 : ℝ) * dyadicTailSeq 1 j / 2) * (2 : ℝ) ^ j := by rw [← h1]; ring
      _ ≤ (dyadicStepProb 1 j / 2) * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlo zero_le_two) (by positivity)
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp ((hharm.mul_left 4).congr fun _ ↦ by ring))

/-! ### 3. Definition 1.1 (`\label{ceskonv2}`) Weight-Index Discrepancy -/

private lemma cesaroCoeff_half_sq_bounds (n : ℕ) :
    (5 / 4 : ℝ) * (n : ℝ) + 1 ≤ (cesaroCoeff (1 / 2) n) ^ 2 ∧
      (cesaroCoeff (1 / 2) n) ^ 2 ≤ (4 / 3 : ℝ) * (n : ℝ) + 1 := by
  induction n with
  | zero => norm_num [cesaroCoeff_zero]
  | succ n ih =>
    rw [cesaroCoeff_succ]
    have hrew : (cesaroCoeff (1 / 2) n * (1 / 2 + (n : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 =
        (cesaroCoeff (1 / 2) n) ^ 2 * (2 * (n : ℝ) + 3) ^ 2 / (4 * ((n : ℝ) + 1) ^ 2) := by
      field_simp; ring
    rw [hrew, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ih.1 (sq_nonneg (2 * (n : ℝ) + 3)),
        sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ih.2 (sq_nonneg (2 * (n : ℝ) + 3)),
        sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

private lemma cesaroCoeff_neg_half_sq_le (u : ℕ) :
    (cesaroCoeff (1 / 2 - 1) u) ^ 2 ≤ 1 / ((u : ℝ) + 1) := by
  induction u with
  | zero => norm_num [cesaroCoeff_zero]
  | succ u ih =>
    rw [cesaroCoeff_succ]
    have hrew : (cesaroCoeff (1 / 2 - 1) u * (1 / 2 - 1 + (u : ℝ) + 1) / ((u : ℝ) + 1)) ^ 2 =
        (cesaroCoeff (1 / 2 - 1) u) ^ 2 * (2 * (u : ℝ) + 1) ^ 2 / (4 * ((u : ℝ) + 1) ^ 2) := by
      field_simp; ring
    rw [hrew, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (u : ℝ) + 1))
    have h1 : (cesaroCoeff (1 / 2 - 1) u) ^ 2 * (2 * (u : ℝ) + 1) ^ 2 * ((u : ℝ) + 1) ≤
        (2 * (u : ℝ) + 1) ^ 2 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (u : ℝ) + 1)).mp (hmul.trans_eq (by field_simp))
    nlinarith [sq_nonneg (u : ℝ), Nat.cast_nonneg (α := ℝ) u, h1]

private lemma cesaroCoeff_neg_half_sq_ge {u : ℕ} (hu : 1 ≤ u) :
    1 / (4 * (u : ℝ)) ≤ (cesaroCoeff (1 / 2 - 1) u) ^ 2 := by
  induction u, hu using Nat.le_induction with
  | base => norm_num [cesaroCoeff_one]
  | succ u hu ih =>
    rw [cesaroCoeff_succ]
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
    have hrew : (cesaroCoeff (1 / 2 - 1) u * (1 / 2 - 1 + (u : ℝ) + 1) / ((u : ℝ) + 1)) ^ 2 =
        (cesaroCoeff (1 / 2 - 1) u) ^ 2 * (2 * (u : ℝ) + 1) ^ 2 / (4 * ((u : ℝ) + 1) ^ 2) := by
      field_simp; ring
    rw [hrew, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (u : ℝ) + 1))
    have h1 : (2 * (u : ℝ) + 1) ^ 2 ≤
        4 * (u : ℝ) * ((cesaroCoeff (1 / 2 - 1) u) ^ 2 * (2 * (u : ℝ) + 1) ^ 2) := by
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (u : ℝ))).mp
        (by simpa [div_eq_inv_mul] using hmul)
      linarith
    nlinarith [sq_nonneg (u : ℝ), h1]

private lemma tendsto_prod_atTop_nat {f g : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop) : Tendsto (fun m : ℕ ↦ (f m, g m)) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]
  exact hf.prodMk hg

/-- For the constant unit array `x = fun _ ↦ 1` at `α = 1 / 2` and `β = 1`,
`IsCesaroSummable2D (1 / 2) 1 (fun _ ↦ 1) 1` holds, whereas replacing `A_{m - k}^{α - 1}` with
`A_{n - k}^{α - 1}` yields `1 / 2` at `(m, n) = (0, 1)`, equals `1` along `(m, m)`, is at most
`3 / 4` along `(m, 2 * m)` for `m ≥ 2`, and therefore fails to converge along `atTop` on `ℕ × ℕ`
(even when restricted to `{p : ℕ × ℕ | p.1 ≤ p.2}`). -/
theorem exists_const_array_ankame_weight_not_tendsto :
    let x : ℕ × ℕ → ℝ := fun _ ↦ 1
    let ankameRatio : ℕ → ℕ → ℝ := fun m n ↦
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (1 / 2 - 1) (n - k) * cesaroCoeff (1 - 1) (n - l) * x (k, l)) /
        (cesaroCoeff (1 / 2) m * cesaroCoeff 1 n)
    IsCesaroSummable2D (1 / 2) 1 x 1 ∧
      ankameRatio 0 1 = 1 / 2 ∧
      (∀ m : ℕ, ankameRatio m m = 1) ∧
      (∀ m : ℕ, 2 ≤ m → ankameRatio m (2 * m) ≤ 3 / 4) ∧
      (∀ L : ℝ, ¬ Tendsto (fun p : ℕ × ℕ ↦ ankameRatio p.1 p.2)
        (atTop ⊓ 𝓟 {p : ℕ × ℕ | p.1 ≤ p.2}) (𝓝 L)) ∧
      ¬ Tendsto (fun p : ℕ × ℕ ↦ ankameRatio p.1 p.2) atTop (𝓝 1) := by
  intro x ankameRatio
  have hsimp : ∀ m n : ℕ, ankameRatio m n =
      (∑ k ∈ Finset.range (m + 1), cesaroCoeff (1 / 2 - 1) (n - k)) / cesaroCoeff (1 / 2) m :=
    fun m n ↦ by
      dsimp [ankameRatio, x]
      simp only [sub_self, cesaroCoeff_zero_param, mul_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, cesaroCoeff_one_param, Nat.cast_add, Nat.cast_one]
      rw [← Finset.mul_sum, mul_comm ((n : ℝ) + 1), mul_div_mul_right _ _ (by positivity)]
  have hsum_const : IsCesaroSummable2D (1 / 2) 1 x 1 := by
    rw [isCesaroSummable2D_iff]
    dsimp only [x]
    simp_rw [cesaroMean2D_const (by norm_num : (-1 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1) 1]
    exact tendsto_const_nhds
  have h01 : ankameRatio 0 1 = 1 / 2 := by
    rw [hsimp 0 1]; norm_num [cesaroCoeff_one, cesaroCoeff_zero]
  have hdiag : ∀ m : ℕ, ankameRatio m m = 1 := fun m ↦ by
    rw [hsimp m m, sum_range_add_one_cesaroCoeff_sub_one,
      div_self (cesaroCoeff_ne_zero (by norm_num) m)]
  have hdouble : ∀ m : ℕ, 2 ≤ m → ankameRatio m (2 * m) ≤ 3 / 4 := fun m hm ↦ by
    rw [hsimp m (2 * m)]
    have hsplit : cesaroCoeff (1 / 2) (2 * m) =
        cesaroCoeff (1 / 2) (m - 1) +
          ∑ k ∈ Finset.range (m + 1), cesaroCoeff (1 / 2 - 1) (2 * m - k) := by
      have htot := (sum_range_add_one_cesaroCoeff_sub_one' (1 / 2) (2 * m)).symm
      rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add] at htot
      have hfirst : (∑ j ∈ Finset.range m, cesaroCoeff (1 / 2 - 1) j) =
          cesaroCoeff (1 / 2) (m - 1) := by
        simpa [show m - 1 + 1 = m by omega] using
          sum_range_add_one_cesaroCoeff_sub_one' (1 / 2) (m - 1)
      have hsecond : (∑ i ∈ Finset.range (m + 1), cesaroCoeff (1 / 2 - 1) (m + i)) =
          ∑ k ∈ Finset.range (m + 1), cesaroCoeff (1 / 2 - 1) (2 * m - k) := by
        rw [← Finset.sum_range_reflect (fun i ↦ cesaroCoeff (1 / 2 - 1) (m + i)) (m + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show m + (m + 1 - 1 - k) = 2 * m - k by omega]
      rw [htot, hfirst, hsecond]
    have hsq_2m := (cesaroCoeff_half_sq_bounds (2 * m)).2
    have hsq_m1 := (cesaroCoeff_half_sq_bounds (m - 1)).1
    rw [Nat.cast_mul, Nat.cast_ofNat] at hsq_2m
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hsq_m1
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos_m1 : 0 < cesaroCoeff (1 / 2) (m - 1) := cesaroCoeff_pos (by norm_num) (m - 1)
    have hpos_m : 0 < cesaroCoeff (1 / 2) m := cesaroCoeff_pos (by norm_num) m
    have hsq_cmp : (cesaroCoeff (1 / 2) (2 * m)) ^ 2 ≤
        ((7 / 4 : ℝ) * cesaroCoeff (1 / 2) (m - 1)) ^ 2 := by nlinarith
    have hle_74 : cesaroCoeff (1 / 2) (2 * m) ≤ (7 / 4 : ℝ) * cesaroCoeff (1 / 2) (m - 1) := by
      nlinarith [cesaroCoeff_pos (by norm_num : (-1 : ℝ) < 1 / 2) (2 * m)]
    have hmono : cesaroCoeff (1 / 2) (m - 1) ≤ cesaroCoeff (1 / 2) m :=
      cesaroCoeff_monotone (by norm_num) (by omega)
    rw [div_le_iff₀ hpos_m]; linarith
  have hnot_sec : ∀ L : ℝ, ¬ Tendsto (fun p : ℕ × ℕ ↦ ankameRatio p.1 p.2)
      (atTop ⊓ 𝓟 {p : ℕ × ℕ | p.1 ≤ p.2}) (𝓝 L) := by
    intro L hL
    have emb1 : Tendsto (fun m : ℕ ↦ (m, m)) atTop (atTop ⊓ 𝓟 {p : ℕ × ℕ | p.1 ≤ p.2}) :=
      tendsto_inf.mpr ⟨tendsto_prod_atTop_nat tendsto_id tendsto_id,
        tendsto_principal.mpr (Filter.Eventually.of_forall fun m ↦ show m ≤ m from le_rfl)⟩
    have emb2 : Tendsto (fun m : ℕ ↦ (m, 2 * m)) atTop (atTop ⊓ 𝓟 {p : ℕ × ℕ | p.1 ≤ p.2}) :=
      tendsto_inf.mpr ⟨tendsto_prod_atTop_nat tendsto_id
          (tendsto_atTop_mono (fun m : ℕ ↦ by simp only [id_eq]; omega) tendsto_id),
        tendsto_principal.mpr (Filter.Eventually.of_forall fun m ↦ show m ≤ 2 * m by omega)⟩
    have hL1 : L = 1 := by
      have hc := hL.comp emb1
      simp only [Function.comp_def, hdiag] at hc
      exact tendsto_nhds_unique hc tendsto_const_nhds
    have hL34 : L ≤ 3 / 4 := le_of_tendsto (hL.comp emb2) <| by
      filter_upwards [Ici_mem_atTop 2] with m hm; exact hdouble m hm
    linarith
  exact ⟨hsum_const, h01, hdiag, hdouble, hnot_sec,
    fun h1 ↦ hnot_sec 1 (h1.mono_left inf_le_left)⟩

/-! ### 4. Theorems 1.2 and 4.1 Unnormalized Centering `- μ` Counterexamples -/

private noncomputable def radShiftVal (x : ℝ) : ℝ :=
  if 0 ≤ x then 3 else 1

private lemma measurable_radShiftVal : Measurable radShiftVal :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma radShiftVal_bounds (x : ℝ) : 1 ≤ radShiftVal x ∧ radShiftVal x ≤ 3 := by
  dsimp [radShiftVal]; split_ifs <;> constructor <;> norm_num

private lemma abs_radShiftVal_le (x : ℝ) : |radShiftVal x| ≤ 3 :=
  abs_le.mpr ⟨by linarith [(radShiftVal_bounds x).1], (radShiftVal_bounds x).2⟩

private lemma radShiftIID_exists (ι : Type) [Nonempty ι] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ι → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        iIndepFun X P ∧ (∀ i : ι, IdentDistrib (X i) X₀ P P) ∧
        Measurable X₀ ∧ (∀ i : ι, ∀ ω : Ω, 1 ≤ X i ω) ∧
        (∀ ω : Ω, X₀ ω = 1 ∨ X₀ ω = 3) ∧ (∀ ω : Ω, |X₀ ω| ≤ 3) ∧ ∫ ω, X₀ ω ∂P = 2 := by
  let i₀ : ι := Classical.arbitrary ι
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let Ω : Type := ι → ℝ
  let P₀ : Measure Ω := Measure.infinitePi (Function.const ι ν)
  let X : ι → Ω → ℝ := fun i ω ↦ radShiftVal (ω i)
  let X₀ : Ω → ℝ := X i₀
  have hBase : IsIIDSample (fun (i : ι) (ω : Ω) ↦ ω i) ν P₀ :=
    isIIDSample_eval_infinitePi ν
  have hIID : IsIIDSample (fun (i : ι) ↦ radShiftVal ∘ fun (ω : Ω) ↦ ω i)
      (ν.map radShiftVal) P₀ :=
    hBase.comp_measurable measurable_radShiftVal
  have hmap0 : P₀.map (fun ω : Ω ↦ ω i₀) = ν := hBase.map_eq i₀
  have hpos : ∀ (r v : ℝ), (r = 1 ∨ r = -1) → radShiftVal r = v →
      P₀ {ω | X₀ ω = v} ≠ 0 := fun r v hr hv ↦ by
    have heq : {ω : Ω | X₀ ω = v} = (fun ω ↦ ω i₀) ⁻¹' (radShiftVal ⁻¹' {v}) := rfl
    rw [heq, ← Measure.map_apply (hBase.measurable i₀)
      (measurable_radShiftVal (measurableSet_singleton v)), hmap0]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hv)))
    rw [TauCeti.Probability.rademacherMeasure_singleton r]
    rcases hr with rfl | rfl <;> norm_num
  have hmean : ∫ ω, X₀ ω ∂P₀ = 2 := by
    have h1 : ∫ x, radShiftVal x ∂(P₀.map (fun ω : Ω ↦ ω i₀)) = ∫ ω, X₀ ω ∂P₀ :=
      integral_map (hBase.measurable i₀).aemeasurable measurable_radShiftVal.aestronglyMeasurable
    rw [hmap0, TauCeti.Probability.integral_rademacherMeasure] at h1
    norm_num [radShiftVal] at h1
    exact h1.symm
  refine ⟨Ω, inferInstance, P₀, X, X₀, inferInstance, hIID.isProbabilityMeasure_left,
    not_ae_eq_const_of_two_values (by norm_num)
      (hpos 1 3 (Or.inl rfl) (by norm_num [radShiftVal]))
      (hpos (-1) 1 (Or.inr rfl) (by norm_num [radShiftVal])),
    hIID.iIndepFun, fun i ↦ hIID.identDistrib i i₀, hIID.measurable i₀,
    fun i ω ↦ (radShiftVal_bounds (ω i)).1,
    fun ω ↦ by dsimp [X₀, X, radShiftVal]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl],
    fun ω ↦ abs_radShiftVal_le (ω i₀), hmean⟩

/-- There exist a nontrivial probability space `(Ω, P)` and a non-degenerate bounded i.i.d.
sequence `X : ℕ → Ω → ℝ` with generic variable `X₀` satisfying `|X₀ ω| ≤ 3` everywhere,
`∫ ω, X₀ ω ∂P = 2`, and finite moments of all polynomial and logarithmic orders, such that for
`μ = 2`, `ε = 1 / 2`, and every `0 < α ≤ 1`, the unnormalized series
`∑ n, P(|∑_{k=0}^n A_{n - k}^{α - 1} X_k - 2| > A_n^α (1 / 2))` is not summable. -/
theorem exists_iid_bounded_unnormalized_complete_series_not_summable_1D :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        iIndepFun X P ∧ (∀ k : ℕ, IdentDistrib (X k) X₀ P P) ∧
        (∀ ω : Ω, |X₀ ω| ≤ 3) ∧ ∫ ω, X₀ ω ∂P = 2 ∧
        (∀ (p : ℝ), 0 ≤ p → ∀ q : ℕ,
          Integrable (fun ω ↦ |X₀ ω| ^ p * (cesaroLogPlus |X₀ ω|) ^ q) P) ∧
        ∀ α : ℝ, 0 < α → α ≤ 1 →
          ¬ Summable (fun n : ℕ ↦ P.real {ω | cesaroCoeff α n * (1 / 2) <
            |(∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * X k ω) - 2|}) := by
  obtain ⟨Ω, _, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, hmeas0, hge1, _, habs, hmean⟩ :=
    radShiftIID_exists ℕ
  refine ⟨Ω, inferInstance, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, habs, hmean, ?_,
    fun α hα0 _ hsum ↦ ?_⟩
  · intro p hp q
    refine Integrable.of_bound
      (((continuous_abs.measurable.comp hmeas0).pow_const p).mul
        ((measurable_cesaroLogPlus.comp
          (continuous_abs.measurable.comp hmeas0)).pow_const q)).aestronglyMeasurable
      ((3 : ℝ) ^ p * (cesaroLogPlus 3) ^ q) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (pow_nonneg (cesaroLogPlus_nonneg _) q))]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (habs ω) hp)
      (pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
        (cesaroLogPlus_le_cesaroLogPlus (abs_nonneg _) (habs ω)) q)
      (pow_nonneg (cesaroLogPlus_nonneg _) q) (by positivity)
  · have hev1 : ∀ᶠ n : ℕ in atTop,
        P.real {ω : Ω | cesaroCoeff α n * (1 / 2) <
          |(∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * X k ω) - 2|} = 1 := by
      filter_upwards [(cesaroCoeff_tendsto_atTop hα0).eventually_gt_atTop 4] with n hn
      have huniv : {ω : Ω | cesaroCoeff α n * (1 / 2) <
          |(∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * X k ω) - 2|} = Set.univ := by
        ext ω; simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
        have hge : cesaroCoeff α n ≤
            ∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * X k ω := by
          rw [← sum_range_add_one_cesaroCoeff_sub_one α n]
          exact Finset.sum_le_sum fun k _ ↦
            le_mul_of_one_le_right (cesaroCoeff_pos (by linarith) (n - k)).le (hge1 k ω)
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      rw [huniv, probReal_univ]
    exact one_ne_zero (tendsto_nhds_unique
      (tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm)) hsum.tendsto_atTop_zero)

/-- There exist a nontrivial probability space `(Ω, P)` and a non-degenerate bounded i.i.d. field
`X : ℕ × ℕ → Ω → ℝ` with generic variable `X₀` satisfying `|X₀ ω| ≤ 3` everywhere,
`∫ ω, X₀ ω ∂P = 2`, and `Integrable (fun ω ↦ completeTailWeight α β |X₀ ω|) P` for all `α, β`, such
that for `μ = 2`, `ε = 1 / 2`, and every `0 < α ≤ 1` and `0 < β ≤ 1`, the unnormalized
two-parameter series
`∑ (m, n), P(|∑_{k=0}^m ∑_{l=0}^n A_{m-k}^{α-1} A_{n-l}^{β-1} X_{k,l} - 2| > A_m^α A_n^β (1/2))`
is not summable. -/
theorem exists_iid_bounded_unnormalized_complete_series_not_summable_2D :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ × ℕ → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        iIndepFun X P ∧ (∀ p : ℕ × ℕ, IdentDistrib (X p) X₀ P P) ∧
        (∀ ω : Ω, |X₀ ω| ≤ 3) ∧ ∫ ω, X₀ ω ∂P = 2 ∧
        (∀ α β : ℝ, Integrable (fun ω ↦ completeTailWeight α β |X₀ ω|) P) ∧
        ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
          ¬ Summable (fun p : ℕ × ℕ ↦ P.real {ω |
            cesaroCoeff α p.1 * cesaroCoeff β p.2 * (1 / 2) <
              |(∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
                cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * X (k, l) ω) -
                2|}) := by
  obtain ⟨Ω, _, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, hmeas0, hge1, h13, habs, hmean⟩ :=
    radShiftIID_exists (ℕ × ℕ)
  refine ⟨Ω, inferInstance, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, habs, hmean, ?_,
    fun α β hα0 _ _ _ hsum ↦ ?_⟩
  · intro α β
    let B : ℝ := max (completeTailWeight α β 1) (completeTailWeight α β 3)
    refine Integrable.of_bound
      ((measurable_completeTailWeight α β).comp
        (continuous_abs.measurable.comp hmeas0)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (completeTailWeight_nonneg α β _)]
    rcases h13 ω with h1 | h3
    · rw [h1, abs_of_pos (by norm_num)]; exact le_max_left _ _
    · rw [h3, abs_of_pos (by norm_num)]; exact le_max_right _ _
  · have hinj : Function.Injective (fun m : ℕ ↦ (m, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
    have hslice := hsum.comp_injective hinj
    have hev1 : ∀ᶠ m : ℕ in atTop,
        ((fun p : ℕ × ℕ ↦ P.real {ω |
          cesaroCoeff α p.1 * cesaroCoeff β p.2 * (1 / 2) <
            |(∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
              cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * X (k, l) ω) -
              2|}) ∘ fun m : ℕ ↦ (m, (0 : ℕ))) m = 1 := by
      filter_upwards [(cesaroCoeff_tendsto_atTop hα0).eventually_gt_atTop 4] with m hm
      dsimp only [Function.comp_apply]
      have huniv : {ω : Ω | cesaroCoeff α m * cesaroCoeff β 0 * (1 / 2) <
          |(∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range 1,
            cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (0 - l) * X (k, l) ω) - 2|} =
          Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, Set.mem_univ, iff_true, cesaroCoeff_zero, mul_one,
          Finset.sum_range_one, Nat.sub_zero]
        have hge : cesaroCoeff α m ≤
            ∑ k ∈ Finset.range (m + 1), cesaroCoeff (α - 1) (m - k) * X (k, 0) ω := by
          rw [← sum_range_add_one_cesaroCoeff_sub_one α m]
          exact Finset.sum_le_sum fun k _ ↦
            le_mul_of_one_le_right (cesaroCoeff_pos (by linarith) (m - k)).le (hge1 (k, 0) ω)
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      rw [huniv, probReal_univ]
    exact one_ne_zero (tendsto_nhds_unique
      (tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm)) hslice.tendsto_atTop_zero)

/-! ### 5. Theorem 1.3 (`\label{thmzwei}`) Parenthesization Witness at `d = 3` -/

/-- In dimension `d = 3` at exponent `r = 1`, there exist a nontrivial probability space `(Ω, P)`
and a non-degenerate symmetric i.i.d. array `X : (Fin 3 → ℕ+) → Ω → ℝ` with generic variable `X₀`
such that `E[|X₀| log⁺(|X₀|^2)] < ∞` and `E[X₀] = 0`, whereas `E[|X₀| (log⁺ |X₀|)^2] = ∞` and the
rectangular strong law `S_n / |n| → 0` fails almost surely. -/
theorem exists_iid_dim3_logPlus_pow_inside_not_slln :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : (Fin 3 → ℕ+) → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        iIndepFun X P ∧ (∀ k : Fin 3 → ℕ+, IdentDistrib (X k) X₀ P P) ∧
        Integrable X₀ P ∧ ∫ ω, X₀ ω ∂P = 0 ∧
        Integrable (fun ω ↦ |X₀ ω| ^ (1 : ℝ) * cesaroLogPlus (|X₀ ω| ^ (3 - 1))) P ∧
        ¬ Integrable (fun ω ↦ |X₀ ω| ^ (1 : ℝ) * (cesaroLogPlus |X₀ ω|) ^ (3 - 1)) P ∧
        ¬ (∀ᵐ ω ∂P, Tendsto (fun n : Fin 3 → ℕ+ ↦
          boxPartialSum X n ω / (prodPosInt 3 n : ℝ) ^ (1 / (1 : ℝ))) atTop (𝓝 0)) := by
  have hθ_pos : (0 : ℝ) < 5 / 2 := by norm_num
  let k₀ : Fin 3 → ℕ+ := fun _ ↦ 1
  obtain ⟨Ω, _, P, X, X₀, hNontriv, hP, hnondeg, hind, hident, hsymm, _, hint_iff⟩ :=
    dyadicSymmIID_exists (Fin 3 → ℕ+) hθ_pos
  have hmeas_in : Measurable (fun x : ℝ ↦ |x| ^ (1 : ℝ) * cesaroLogPlus (|x| ^ (3 - 1))) :=
    (continuous_abs.measurable.pow_const 1).mul
      (measurable_cesaroLogPlus.comp (continuous_abs.measurable.pow_const 2))
  have hint_inside :
      Integrable (fun ω ↦ |X₀ ω| ^ (1 : ℝ) * cesaroLogPlus (|X₀ ω| ^ (3 - 1))) P := by
    rw [hint_iff _ hmeas_in]
    have hp32 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
    have hdom := summable_prod_bool_of_summable (fun _ ↦ by positivity) hp32
    refine hdom.of_nonneg_of_le
      (fun z ↦ mul_nonneg (div_nonneg (dyadicStepProb_pos hθ_pos.le z.1).le zero_le_two)
        (abs_nonneg _)) fun z ↦ ?_
    rw [abs_dyadicSymmVal, Real.rpow_one, show (3 - 1 : ℕ) = 2 by rfl,
      abs_of_nonneg (mul_nonneg (by positivity) (cesaroLogPlus_nonneg _))]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_bd : cesaroLogPlus (((2 : ℝ) ^ z.1) ^ 2) ≤ 2 * ((z.1 : ℝ) + 1) := by
      rw [cesaroLogPlus_def, ← pow_mul, mul_comm z.1 2, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) z.1])
      linarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 2 * (z.1 : ℝ)) hlog2]
    have hu : (0 : ℝ) < (z.1 : ℝ) + 1 := by positivity
    have hrpow_eq : ((z.1 : ℝ) + 1) / ((z.1 : ℝ) + 1) ^ (5 / 2 : ℝ) =
        (((z.1 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg hu.le]
      nth_rw 1 [← Real.rpow_one ((z.1 : ℝ) + 1)]
      rw [← Real.rpow_sub hu]; congr 1; norm_num
    calc (dyadicStepProb (5 / 2) z.1 / 2) *
          ((2 : ℝ) ^ z.1 * cesaroLogPlus (((2 : ℝ) ^ z.1) ^ 2))
        ≤ (dyadicTailSeq (5 / 2) z.1 / 2) * ((2 : ℝ) ^ z.1 * (2 * ((z.1 : ℝ) + 1))) :=
          mul_le_mul (div_le_div_of_nonneg_right (dyadicStepProb_bounds hθ_pos.le z.1).2
              zero_le_two)
            (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
            (mul_nonneg (by positivity) (cesaroLogPlus_nonneg _))
            (div_nonneg (dyadicTailSeq_pos _ _).le zero_le_two)
      _ = ((z.1 : ℝ) + 1) / ((z.1 : ℝ) + 1) ^ (5 / 2 : ℝ) := by rw [dyadicTailSeq]; field_simp
      _ = (((z.1 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := hrpow_eq
  have hX₀_aem : AEMeasurable X₀ P := (hident k₀).aemeasurable_snd
  have hint_X₀ : Integrable X₀ P :=
    hint_inside.mono' hX₀_aem.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.rpow_one]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_cesaroLogPlus _))
  have hmean0 : ∫ ω, X₀ ω ∂P = 0 := by
    have heq := (IdentDistrib.mk hX₀_aem hX₀_aem.neg hsymm).integral_eq
    simp only [Pi.neg_apply, integral_neg] at heq
    linarith
  have hmeas_out : Measurable (fun x : ℝ ↦ |x| ^ (1 : ℝ) * (cesaroLogPlus |x|) ^ (3 - 1)) :=
    (continuous_abs.measurable.pow_const 1).mul
      ((measurable_cesaroLogPlus.comp continuous_abs.measurable).pow_const 2)
  have hnot_outside :
      ¬ Integrable (fun ω ↦ |X₀ ω| ^ (1 : ℝ) * (cesaroLogPlus |X₀ ω|) ^ (3 - 1)) P := by
    intro hint_out
    have hsum_z := (hint_iff _ hmeas_out).mp hint_out
    have hinj : Function.Injective (fun j : ℕ ↦ (j + 1, true)) :=
      fun _ _ h ↦ Nat.succ.inj (Prod.mk.inj h).1
    have hsum_j := hsum_z.comp_injective hinj
    let c : ℝ := (Real.log 2) ^ 2 / 16
    have hc_pos : 0 < c := by
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      dsimp [c]; positivity
    have hdiv_half : Summable (fun j : ℕ ↦ c * (((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
      refine hsum_j.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
      dsimp only [Function.comp_apply]
      rw [abs_dyadicSymmVal, Real.rpow_one, show (3 - 1 : ℕ) = 2 by rfl,
        abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_ge : (Real.log 2 / 2) * ((j : ℝ) + 2) ≤ cesaroLogPlus ((2 : ℝ) ^ (j + 1)) := by
        rw [cesaroLogPlus_def]
        refine le_trans ?_ (le_max_left (Real.log ((2 : ℝ) ^ (j + 1))) 1)
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hsq_ge : ((Real.log 2) ^ 2 / 4) * ((j : ℝ) + 2) ^ 2 ≤
          (cesaroLogPlus ((2 : ℝ) ^ (j + 1))) ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity) hlog_ge 2,
          show ((Real.log 2 / 2) * ((j : ℝ) + 2)) ^ 2 =
            ((Real.log 2) ^ 2 / 4) * ((j : ℝ) + 2) ^ 2 by ring]
      have hu : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hrpow_eq : ((j : ℝ) + 2) ^ 2 / (((j + 1 : ℕ) : ℝ) + 1) ^ (5 / 2 : ℝ) =
          (((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring,
          show ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 by push_cast; ring,
          ← Real.rpow_natCast ((j : ℝ) + 2) 2, ← Real.rpow_sub hu, ← Real.rpow_neg hu.le]
        congr 1; norm_num
      calc c * (((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹
          = ((1 / 2 : ℝ) * dyadicTailSeq (5 / 2) (j + 1) / 2) * (2 : ℝ) ^ (j + 1) *
              (((Real.log 2) ^ 2 / 4) * ((j : ℝ) + 2) ^ 2) := by
            dsimp [c]; rw [← hrpow_eq, dyadicTailSeq]; field_simp; ring
        _ ≤ (dyadicStepProb (5 / 2) (j + 1) / 2) *
              ((2 : ℝ) ^ (j + 1) * (cesaroLogPlus ((2 : ℝ) ^ (j + 1))) ^ 2) := by
            simpa only [mul_assoc] using mul_le_mul
              (div_le_div_of_nonneg_right (dyadicStepProb_bounds hθ_pos.le (j + 1)).1 zero_le_two)
              (mul_le_mul_of_nonneg_left hsq_ge (pow_nonneg zero_le_two (j + 1)))
              (by positivity) (div_nonneg (dyadicStepProb_pos hθ_pos.le _).le zero_le_two)
    have hshift : Summable (fun j : ℕ ↦ (((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
      (hdiv_half.mul_left c⁻¹).congr fun _ ↦ inv_mul_cancel_left₀ hc_pos.ne' _
    linarith [Real.summable_nat_rpow_inv.mp ((summable_nat_add_iff 2).mp hshift)]
  exact ⟨Ω, inferInstance, P, X, X₀, hNontriv, hP, hnondeg, hind,
    hident, hint_X₀, hmean0, hint_inside, hnot_outside, fun hslln ↦
      hnot_outside ((multiIndex_slln_ae_iff (by omega : 1 ≤ 3) zero_lt_one one_lt_two
        hident hind).mp hslln).1⟩

/-! ### 6. Theorem 3.1 (`\label{thmprob}`) Unweighted vs. Weight-Adjusted Truncation -/

/-- Two-dimensional unweighted truncated Cesàro mean of order `(α, β)` for a random variable `X₀`
under `P` at indices `(m, n)`, formed using the uniform truncation threshold
`|X₀ ω| ≤ A_m^α A_n^β` across all summands. -/
noncomputable def unweightedTruncMean2D {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ)
    (P : Measure Ω) (X₀ : Ω → ℝ) (m n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
    cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) *
      ∫ ω, (if |X₀ ω| ≤ cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
    (cesaroCoeff α m * cesaroCoeff β n)

/-- Definitional unfolding of `unweightedTruncMean2D` as a two-parameter array. -/
theorem unweightedTruncMean2D_def {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ)
    (P : Measure Ω) (X₀ : Ω → ℝ) :
    unweightedTruncMean2D α β P X₀ = fun m n ↦
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) *
          ∫ ω, (if |X₀ ω| ≤ cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
        (cesaroCoeff α m * cesaroCoeff β n) := by rfl

/-- Pointwise evaluation formula for `unweightedTruncMean2D`. -/
@[simp, grind =]
theorem unweightedTruncMean2D_apply {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ)
    (P : Measure Ω) (X₀ : Ω → ℝ) (m n : ℕ) :
    unweightedTruncMean2D α β P X₀ m n =
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) *
          ∫ ω, (if |X₀ ω| ≤ cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
        (cesaroCoeff α m * cesaroCoeff β n) := by rfl

/-- For `α > -1` and `β > -1`, `unweightedTruncMean2D` simplifies to the single unweighted
truncated expectation `∫ ω, (if |X₀ ω| ≤ A_m^α A_n^β then X₀ ω else 0) ∂P`. -/
theorem unweightedTruncMean2D_eq_integral {Ω : Type*} [MeasurableSpace Ω] {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (P : Measure Ω) (X₀ : Ω → ℝ) (m n : ℕ) :
    unweightedTruncMean2D α β P X₀ m n =
      ∫ ω, (if |X₀ ω| ≤ cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P := by
  rw [unweightedTruncMean2D_apply]
  let I : ℝ := ∫ ω, (if |X₀ ω| ≤ cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P
  have hinner : ∀ k ∈ Finset.range (m + 1),
      (∑ l ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * I) =
      cesaroCoeff (α - 1) (m - k) * (cesaroCoeff β n * I) := fun k _ ↦ by
    simp_rw [mul_assoc (cesaroCoeff (α - 1) (m - k)), ← Finset.mul_sum, ← Finset.sum_mul,
      sum_range_add_one_cesaroCoeff_sub_one β n]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_range_add_one_cesaroCoeff_sub_one α m,
    ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (cesaroCoeff_ne_zero hα m) (cesaroCoeff_ne_zero hβ n))]

/-- There exist a nontrivial probability space `(Ω, P)` and a non-degenerate non-negative i.i.d.
random field `X : ℕ × ℕ → Ω → ℝ` with generic variable `X₀` satisfying Feller's tail condition
`n P(|X₀| > n) → 0` such that at `α = β = 1 / 2`, while
`cesaroMean2D (1 / 2) (1 / 2) X m n - cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ m n` converges to `0`
in probability,
`cesaroMean2D (1 / 2) (1 / 2) X m n - unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ m n` does not
converge to `0` in probability along `atTop` on `ℕ × ℕ`. -/
theorem exists_iid_feller_unweighted_truncMean_not_tendsto_prob_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ × ℕ → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ (∀ c : ℝ, ¬ (X₀ =ᵐ[P] fun _ ↦ c)) ∧
        (∀ ω : Ω, 0 ≤ X₀ ω) ∧ iIndepFun X P ∧ (∀ p : ℕ × ℕ, IdentDistrib (X p) X₀ P P) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε <
            |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) p.1 p.2 -
              cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ p.1 p.2|}) atTop (𝓝 0)) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ¬ Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε₀ <
            |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) p.1 p.2 -
              unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ p.1 p.2|}) atTop (𝓝 0) := by
  let pmf := dyadicPosPMF zero_le_one
  let ν : Measure ℕ := pmf.toMeasure
  let val : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j
  let Ω : Type := (ℕ × ℕ) → ℕ
  let P : Measure Ω := Measure.infinitePi (Function.const (ℕ × ℕ) ν)
  have hBase : IsIIDSample (fun (p : ℕ × ℕ) (ω : Ω) ↦ ω p) ν P :=
    isIIDSample_eval_infinitePi ν
  have hIID : IsIIDSample (fun (p : ℕ × ℕ) ↦ val ∘ fun (ω : Ω) ↦ ω p) (ν.map val) P :=
    hBase.comp_measurable Measurable.of_discrete
  let X : ℕ × ℕ → Ω → ℝ := fun p ω ↦ (2 : ℝ) ^ (ω p)
  let X₀ : Ω → ℝ := X (0, 0)
  have hP : IsProbabilityMeasure P := hIID.isProbabilityMeasure_left
  have hmap0 : P.map (fun ω : Ω ↦ ω (0, 0)) = ν := hBase.map_eq (0, 0)
  have hpos : ∀ (j : ℕ) (v : ℝ), val j = v → P {ω | X₀ ω = v} ≠ 0 := fun j v hv ↦ by
    have heq : {ω : Ω | X₀ ω = v} = (fun ω : Ω ↦ ω (0, 0)) ⁻¹' (val ⁻¹' {v}) := rfl
    rw [heq, ← Measure.map_apply (hBase.measurable (0, 0)) MeasurableSet.of_discrete, hmap0]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hv)))
    rw [PMF.toMeasure_apply_singleton pmf j MeasurableSet.of_discrete, dyadicPosPMF_apply]
    exact ENNReal.ofReal_pos.mpr (dyadicStepProb_pos zero_le_one j)
  have htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0) := by
    refine (tendsto_feller_tail_dyadicPosPMF zero_lt_one).congr fun n ↦ ?_
    congr 1
    have heq_set : {ω : Ω | (n : ℝ) < |X₀ ω|} =
        (fun ω : Ω ↦ ω (0, 0)) ⁻¹' {j : ℕ | (n : ℝ) < (2 : ℝ) ^ j} := by
      ext ω
      change (n : ℝ) < |(2 : ℝ) ^ ω (0, 0)| ↔ (n : ℝ) < (2 : ℝ) ^ ω (0, 0)
      rw [abs_of_pos (by positivity)]
    rw [heq_set, measureReal_def, measureReal_def,
      ← Measure.map_apply (hBase.measurable (0, 0)) MeasurableSet.of_discrete, hmap0]
  have hwlln := cesaroMean2D_sub_truncMean_tendsto_prob_zero
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun p ↦ hIID.identDistrib p (0, 0)) hIID.iIndepFun htail
  have hgap : ∀ r : ℕ, 2 ≤ r →
      (1 / 512 : ℝ) ≤ cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r) -
        unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r) := by
    intro r hr
    let n : ℕ := 4 ^ r
    let M : ℝ := cesaroCoeff (1 / 2) n * cesaroCoeff (1 / 2) n
    have hM_pos : 0 < M :=
      mul_pos (cesaroCoeff_pos (by norm_num) n) (cesaroCoeff_pos (by norm_num) n)
    have hM_bounds : (4 : ℝ) ^ r + 1 ≤ M ∧ M ≤ (4 : ℝ) / 3 * (4 : ℝ) ^ r + 1 := by
      have hb := cesaroCoeff_half_sq_bounds n
      dsimp [M, n] at hb ⊢
      rw [Nat.cast_pow, Nat.cast_ofNat] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hunw_back : unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ n n =
        (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v *
            ∫ ω, (if |X₀ ω| ≤ M then X₀ ω else 0) ∂P) / M := by
      rw [unweightedTruncMean2D_apply,
        sum_cesaro_backward_eq (1 / 2) (1 / 2)
          (fun w _ ↦ w * ∫ ω, (if |X₀ ω| ≤ M then X₀ ω else 0) ∂P) n n]
    let diffInt : ℕ → ℕ → ℝ := fun u v ↦
      (∫ ω, (if cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * |X₀ ω| ≤ M
          then X₀ ω else 0) ∂P) -
        ∫ ω, (if |X₀ ω| ≤ M then X₀ ω else 0) ∂P
    have hsub_eq : cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ n n -
        unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ n n =
        (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * diffInt u v) / M := by
      rw [cesaroTruncMean2D_eq_backward, hunw_back]
      dsimp only [M, diffInt]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← mul_sub]
    change (1 / 512 : ℝ) ≤ cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ n n -
      unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ n n
    rw [hsub_eq]
    have hdiff_eq : ∀ u v : ℕ, diffInt u v =
        ∫ j : ℕ, (if M < (2 : ℝ) ^ j ∧
            cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j ≤ M
          then (2 : ℝ) ^ j else 0) ∂ν := by
      intro u v
      have hwu : 0 < cesaroCoeff (1 / 2 - 1) u := cesaroCoeff_pos (by norm_num) u
      have hwv : 0 < cesaroCoeff (1 / 2 - 1) v := cesaroCoeff_pos (by norm_num) v
      have hw_le1 : cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v ≤ 1 :=
        (mul_le_mul_of_nonneg_right
          (cesaroCoeff_sub_one_le_one (by norm_num) (by norm_num) u) hwv.le).trans
          (by simpa using cesaroCoeff_sub_one_le_one (by norm_num) (by norm_num) v)
      let g₁ : ℕ → ℝ := fun j ↦
        if cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j ≤ M
        then (2 : ℝ) ^ j else 0
      let g₂ : ℕ → ℝ := fun j ↦ if (2 : ℝ) ^ j ≤ M then (2 : ℝ) ^ j else 0
      have hg₁_int : Integrable g₁ ν :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
          (M / (cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v))
          (Filter.Eventually.of_forall fun j ↦ by
            dsimp [g₁]; split_ifs with h
            · rw [abs_of_nonneg (by positivity), le_div_iff₀ (mul_pos hwu hwv), mul_comm]
              exact h
            · rw [abs_zero]; exact div_nonneg hM_pos.le (mul_pos hwu hwv).le)
      have hg₂_int : Integrable g₂ ν :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M
          (Filter.Eventually.of_forall fun j ↦ by
            dsimp [g₂]; split_ifs with h
            · rw [abs_of_nonneg (by positivity)]; exact h
            · rw [abs_zero]; exact hM_pos.le)
      have hi₁ : (∫ ω, (if cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * |X₀ ω| ≤ M
          then X₀ ω else 0) ∂P) = ∫ j, g₁ j ∂ν := by
        have hcomp : (fun ω : Ω ↦
            if cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * |X₀ ω| ≤ M
            then X₀ ω else 0) = g₁ ∘ fun ω : Ω ↦ ω (0, 0) := by
          ext ω; simp [g₁, X₀, X, abs_of_pos (pow_pos (two_pos (α := ℝ)) _)]
        have hm := integral_map (μ := P) (hBase.measurable (0, 0)).aemeasurable
          (f := g₁) Measurable.of_discrete.aestronglyMeasurable
        rw [hcomp]; rw [hmap0] at hm; exact hm.symm
      have hi₂ : (∫ ω, (if |X₀ ω| ≤ M then X₀ ω else 0) ∂P) = ∫ j, g₂ j ∂ν := by
        have hcomp : (fun ω : Ω ↦ if |X₀ ω| ≤ M then X₀ ω else 0) =
            g₂ ∘ fun ω : Ω ↦ ω (0, 0) := by
          ext ω; simp [g₂, X₀, X, abs_of_pos (pow_pos (two_pos (α := ℝ)) _)]
        have hm := integral_map (μ := P) (hBase.measurable (0, 0)).aemeasurable
          (f := g₂) Measurable.of_discrete.aestronglyMeasurable
        rw [hcomp]; rw [hmap0] at hm; exact hm.symm
      dsimp [diffInt]
      rw [hi₁, hi₂, ← integral_sub hg₁_int hg₂_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun j ↦ ?_)
      dsimp [g₁, g₂]
      have hwj : cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j ≤
          (2 : ℝ) ^ j := mul_le_of_le_one_left (by positivity) hw_le1
      by_cases h1 : cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j ≤ M <;>
        by_cases h2 : (2 : ℝ) ^ j ≤ M
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
          ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge h2 h.1).elim, sub_self]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨not_le.mp h2, h1⟩).elim, sub_zero]
      · exact False.elim (h1 (hwj.trans h2))
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h.2).elim, sub_self]
    have hdiff_nn : ∀ u v : ℕ, 0 ≤ diffInt u v := fun u v ↦ by
      rw [hdiff_eq]; exact integral_nonneg fun _ ↦ by split_ifs <;> positivity
    let J : Finset ℕ := Finset.Icc (2 ^ (2 * r - 1)) n
    have hJ_sub : J ⊆ Finset.range (n + 1) := fun u hu ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hu).2)
    have h4r_pow : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h4r_ge : (16 : ℝ) ≤ (4 : ℝ) ^ r := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 4) hr
    have hdiff_lo : ∀ u ∈ J, ∀ v ∈ J, (1 / 8 : ℝ) ≤ diffInt u v := by
      intro u hu v hv
      rw [hdiff_eq]
      let f_uv : ℕ → ℝ := fun j ↦
        if M < (2 : ℝ) ^ j ∧
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j ≤ M
        then (2 : ℝ) ^ j else 0
      have hf_int : Integrable f_uv ν :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
          (M / (cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v))
          (Filter.Eventually.of_forall fun j ↦ by
            have hw_pos : 0 < cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v :=
              mul_pos (cesaroCoeff_pos (by norm_num) u) (cesaroCoeff_pos (by norm_num) v)
            dsimp [f_uv]; split_ifs with h
            · rw [abs_of_nonneg (by positivity), le_div_iff₀ hw_pos, mul_comm]; exact h.2
            · rw [abs_zero]; exact div_nonneg hM_pos.le hw_pos.le)
      rw [PMF.integral_eq_tsum pmf f_uv hf_int,
        show (∑' j : ℕ, (pmf j).toReal • f_uv j) = ∑' j : ℕ, dyadicStepProb 1 j * f_uv j from
          tsum_congr fun j ↦ by rw [smul_eq_mul, dyadicPosPMF_toReal]]
      have hsum_nn : Summable (fun j : ℕ ↦ dyadicStepProb 1 j * f_uv j) :=
        ((integrable_toMeasure_iff_summable pmf f_uv).mp hf_int).congr fun j ↦ by
          rw [dyadicPosPMF_toReal, abs_of_nonneg (by dsimp [f_uv]; split_ifs <;> positivity)]
      let K : Finset ℕ := Finset.Icc (2 * r + 2) (4 * r - 1)
      have hu_ge : (2 : ℝ) ^ (2 * r - 1) ≤ (u : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu).1
      have hv_ge : (2 : ℝ) ^ (2 * r - 1) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).1
      have hw_ub : cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v ≤
          1 / (2 : ℝ) ^ (2 * r - 1) := by
        have h1 : (cesaroCoeff (1 / 2 - 1) u) ^ 2 ≤ 1 / (2 : ℝ) ^ (2 * r - 1) :=
          (cesaroCoeff_neg_half_sq_le u).trans
            (one_div_le_one_div_of_le (by positivity) (by linarith))
        have h2 : (cesaroCoeff (1 / 2 - 1) v) ^ 2 ≤ 1 / (2 : ℝ) ^ (2 * r - 1) :=
          (cesaroCoeff_neg_half_sq_le v).trans
            (one_div_le_one_div_of_le (by positivity) (by linarith))
        have hprod_sq : (cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v) ^ 2 ≤
            (1 / (2 : ℝ) ^ (2 * r - 1)) ^ 2 := by
          rw [mul_pow, sq (1 / (2 : ℝ) ^ (2 * r - 1))]
          exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        nlinarith [mul_nonneg (cesaroCoeff_nonneg (by norm_num : (-1 : ℝ) ≤ 1 / 2 - 1) u)
          (cesaroCoeff_nonneg (by norm_num : (-1 : ℝ) ≤ 1 / 2 - 1) v),
          show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * r - 1) by positivity]
      have hK_term : ∀ j ∈ K, (1 / (8 * (r : ℝ))) ≤ dyadicStepProb 1 j * f_uv j := by
        intro j hj
        obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj
        have hM_lt : M < (2 : ℝ) ^ j := by
          have h2 : 4 * (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r + 2) := by
            rw [h4r_pow, pow_add]; norm_num; ring
          linarith [hM_bounds.2, h2, pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_lo]
        have hw_le_M :
            cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j ≤ M := by
          have hsplit_pow : (2 : ℝ) ^ (4 * r - 1) = (2 : ℝ) ^ (2 * r - 1) * (4 : ℝ) ^ r := by
            rw [h4r_pow, ← pow_add, show 2 * r - 1 + 2 * r = 4 * r - 1 by omega]
          calc cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (2 : ℝ) ^ j
              ≤ (1 / (2 : ℝ) ^ (2 * r - 1)) * (2 : ℝ) ^ (4 * r - 1) :=
                mul_le_mul hw_ub (pow_le_pow_right₀ (by norm_num) hj_hi) (by positivity)
                  (by positivity)
            _ = (4 : ℝ) ^ r := by rw [hsplit_pow]; field_simp
            _ ≤ M := by linarith [hM_bounds.1]
        have hf_eq : f_uv j = (2 : ℝ) ^ j := by
          dsimp [f_uv]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hM_lt, hw_le_M⟩).elim]
        rw [hf_eq]
        have hj1_le : (j : ℝ) + 1 ≤ 4 * (r : ℝ) := by exact_mod_cast (show j + 1 ≤ 4 * r by omega)
        calc (1 / (8 * (r : ℝ)))
            ≤ 1 / (2 * ((j : ℝ) + 1)) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = ((1 / 2 : ℝ) * dyadicTailSeq 1 j) * (2 : ℝ) ^ j := by
              rw [dyadicTailSeq, Real.rpow_one]; field_simp
          _ ≤ dyadicStepProb 1 j * (2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right (dyadicStepProb_bounds zero_le_one j).1 (by positivity)
      have hK_card : r ≤ K.card := by dsimp [K]; rw [Nat.card_Icc]; omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      calc (1 / 8 : ℝ)
          = (r : ℝ) * (1 / (8 * (r : ℝ))) := by field_simp
        _ ≤ (K.card : ℝ) * (1 / (8 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hK_card) (by positivity)
        _ ≤ ∑ j ∈ K, dyadicStepProb 1 j * f_uv j := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hK_term
        _ ≤ ∑' j : ℕ, dyadicStepProb 1 j * f_uv j :=
            hsum_nn.sum_le_tsum K fun j _ ↦ mul_nonneg (dyadicStepProb_pos zero_le_one j).le
              (by dsimp [f_uv]; split_ifs <;> positivity)
    have h2r_sq : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hweight_sum : (1 / 8 : ℝ) * cesaroCoeff (1 / 2) n ≤
        ∑ u ∈ J, cesaroCoeff (1 / 2 - 1) u := by
      have hu_term : ∀ u ∈ J, 1 / (2 * (2 : ℝ) ^ r) ≤ cesaroCoeff (1 / 2 - 1) u := fun u hu ↦ by
        have hu1 : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Icc.mp hu).1
        have hu_le : (u : ℝ) ≤ (4 : ℝ) ^ r := by exact_mod_cast (Finset.mem_Icc.mp hu).2
        have hsq : (1 / (2 * (2 : ℝ) ^ r)) ^ 2 ≤ (cesaroCoeff (1 / 2 - 1) u) ^ 2 :=
          calc (1 / (2 * (2 : ℝ) ^ r)) ^ 2
              = 1 / (4 * (4 : ℝ) ^ r) := by rw [div_pow, mul_pow, h2r_sq]; norm_num
            _ ≤ 1 / (4 * (u : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
            _ ≤ (cesaroCoeff (1 / 2 - 1) u) ^ 2 := cesaroCoeff_neg_half_sq_ge hu1
        nlinarith [cesaroCoeff_nonneg (by norm_num : (-1 : ℝ) ≤ 1 / 2 - 1) u,
          show (0 : ℝ) ≤ 1 / (2 * (2 : ℝ) ^ r) by positivity]
      have hJ_card : (2 : ℝ) ^ (2 * r - 1) ≤ (J.card : ℝ) := by
        dsimp [J, n]; rw [Nat.card_Icc]
        have hpow : 4 ^ r = 2 * 2 ^ (2 * r - 1) := by
          calc 4 ^ r = 2 ^ (2 * r) := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
            _ = 2 ^ ((2 * r - 1) + 1) := by rw [show 2 * r - 1 + 1 = 2 * r by omega]
            _ = 2 * 2 ^ (2 * r - 1) := by rw [pow_succ, mul_comm]
        exact_mod_cast (show 2 ^ (2 * r - 1) ≤ 4 ^ r + 1 - 2 ^ (2 * r - 1) by omega)
      have hces_ub : cesaroCoeff (1 / 2) n ≤ 2 * (2 : ℝ) ^ r := by
        have hsq : (cesaroCoeff (1 / 2) n) ^ 2 ≤ (2 * (2 : ℝ) ^ r) ^ 2 := by
          linarith [hM_bounds.2, show (2 * (2 : ℝ) ^ r) ^ 2 = 4 * (4 : ℝ) ^ r by
            rw [mul_pow, h2r_sq]; ring, show M = (cesaroCoeff (1 / 2) n) ^ 2 by dsimp [M]; ring]
        nlinarith [cesaroCoeff_nonneg (by norm_num : (-1 : ℝ) ≤ 1 / 2) n,
          show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ r by positivity]
      have h2r_eq : (2 : ℝ) ^ (2 * r - 1) * (1 / (2 * (2 : ℝ) ^ r)) = (2 : ℝ) ^ r / 4 := by
        have hp : (2 : ℝ) ^ (2 * r - 1) * 2 = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
          rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega, two_mul, pow_add]
        have hp' : (2 : ℝ) ^ (2 * r - 1) = (2 : ℝ) ^ r * (2 : ℝ) ^ r / 2 := by linarith
        rw [hp']; field_simp; ring
      calc (1 / 8 : ℝ) * cesaroCoeff (1 / 2) n
          ≤ (1 / 8 : ℝ) * (2 * (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hces_ub (by norm_num)
        _ = (2 : ℝ) ^ (2 * r - 1) * (1 / (2 * (2 : ℝ) ^ r)) := by rw [h2r_eq]; ring
        _ ≤ (J.card : ℝ) * (1 / (2 * (2 : ℝ) ^ r)) :=
            mul_le_mul_of_nonneg_right hJ_card (by positivity)
        _ ≤ ∑ u ∈ J, cesaroCoeff (1 / 2 - 1) u := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hu_term
    have hdouble_lo : (1 / 512 : ℝ) * M ≤
        ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * diffInt u v := by
      have outer_sub := Finset.sum_le_sum_of_subset_of_nonneg hJ_sub
        (f := fun u ↦ ∑ v ∈ Finset.range (n + 1),
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * diffInt u v)
        fun u _ _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg
          (mul_nonneg (cesaroCoeff_nonneg (by norm_num) u) (cesaroCoeff_nonneg (by norm_num) v))
          (hdiff_nn u v)
      have inner_sub : (∑ u ∈ J, ∑ v ∈ J,
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (1 / 8 : ℝ)) ≤
          ∑ u ∈ J, ∑ v ∈ Finset.range (n + 1),
            cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * diffInt u v :=
        Finset.sum_le_sum fun u hu ↦
          (Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hdiff_lo u hu v hv)
            (mul_nonneg (cesaroCoeff_nonneg (by norm_num) u)
              (cesaroCoeff_nonneg (by norm_num) v))).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun v _ _ ↦ mul_nonneg
            (mul_nonneg (cesaroCoeff_nonneg (by norm_num) u) (cesaroCoeff_nonneg (by norm_num) v))
            (hdiff_nn u v))
      have hfac : (∑ u ∈ J, ∑ v ∈ J,
          cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (1 / 8 : ℝ)) =
          (1 / 8 : ℝ) * (∑ u ∈ J, cesaroCoeff (1 / 2 - 1) u) ^ 2 := by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      calc (1 / 512 : ℝ) * M
          = (1 / 8 : ℝ) * ((1 / 8 : ℝ) * cesaroCoeff (1 / 2) n) ^ 2 := by dsimp [M]; ring
        _ ≤ (1 / 8 : ℝ) * (∑ u ∈ J, cesaroCoeff (1 / 2 - 1) u) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (mul_nonneg (by norm_num) (cesaroCoeff_nonneg (by norm_num) n)) hweight_sum 2)
              (by norm_num)
        _ = ∑ u ∈ J, ∑ v ∈ J,
              cesaroCoeff (1 / 2 - 1) u * cesaroCoeff (1 / 2 - 1) v * (1 / 8 : ℝ) := hfac.symm
        _ ≤ _ := inner_sub.trans outer_sub
    exact (le_div_iff₀ hM_pos).mpr hdouble_lo
  refine ⟨Ω, inferInstance, P, X, X₀, inferInstance, hP,
    not_ae_eq_const_of_two_values (by norm_num) (hpos 0 1 (by norm_num [val]))
      (hpos 1 2 (by norm_num [val])),
    fun _ ↦ by positivity, hIID.iIndepFun, fun p ↦ hIID.identDistrib p (0, 0),
    htail, hwlln, 1 / 2048, by norm_num, fun hunw ↦ ?_⟩
  have hr_le : ∀ r : ℕ, id r ≤ 4 ^ r := fun r ↦ by
    simp only [id_eq]
    induction r with
    | zero => omega
    | succ r ih =>
      have hp : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by decide)
      rw [pow_succ]; omega
  have hpow4 : Tendsto (fun r : ℕ ↦ (4 ^ r, 4 ^ r)) atTop atTop :=
    tendsto_prod_atTop_nat (tendsto_atTop_mono hr_le tendsto_id)
      (tendsto_atTop_mono hr_le tendsto_id)
  have h1 := ((hwlln (1 / 2048) (by norm_num)).comp hpow4).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := (hunw.comp hpow4).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_all : ∀ᶠ r : ℕ in atTop,
      2 ≤ r ∧
        P.real {ω | (1 / 2048 : ℝ) <
          |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r) -
            cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r)|} < 1 / 2 ∧
        P.real {ω | (1 / 2048 : ℝ) <
          |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r) -
            unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r)|} < 1 / 2 :=
    (eventually_ge_atTop 2).and (h1.and h2)
  obtain ⟨r, hr2, hr_w, hr_u⟩ := hev_all.exists
  let A_w : Set Ω := {ω | (1 / 2048 : ℝ) <
    |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r) -
      cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r)|}
  let A_u : Set Ω := {ω | (1 / 2048 : ℝ) <
    |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r) -
      unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r)|}
  have hlt_one : P.real (A_w ∪ A_u) < 1 :=
    (measureReal_union_le A_w A_u).trans_lt (by
      have hw : P.real A_w < 1 / 2 := hr_w
      have hu : P.real A_u < 1 / 2 := hr_u
      linarith)
  obtain ⟨ω, hω⟩ := Set.nonempty_compl.mpr fun huniv : A_w ∪ A_u = Set.univ ↦ by
    rw [huniv, probReal_univ] at hlt_one; linarith
  have hle_w : |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r) -
      cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r)| ≤ 1 / 2048 :=
    not_lt.mp fun h ↦ hω (Or.inl h)
  have hle_u : |cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r) -
      unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r)| ≤ 1 / 2048 :=
    not_lt.mp fun h ↦ hω (Or.inr h)
  have h := abs_sub_le
    (cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r))
    (cesaroMean2D (1 / 2) (1 / 2) (fun q ↦ X q ω) (4 ^ r) (4 ^ r))
    (unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r))
  rw [abs_sub_comm] at hle_w
  linarith [hgap r hr2, le_abs_self (cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r) -
    unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ (4 ^ r) (4 ^ r))]

/-! ### 7. Appendix `(A.4)` (`\label{dreic}`) Concrete Integral Discrepancies -/

/-- At `x = Real.exp 1`, the interval integral `∫ y in 1..e, e * y⁻¹` equals `e`, which differs
from `(1 / 2) * e * log e = e / 2`. -/
theorem appendix_dreic_discrepancy_gt_half :
    (∫ y in (1 : ℝ)..Real.exp 1, Real.exp 1 * y⁻¹) = Real.exp 1 ∧
      Real.exp 1 ≠ (1 / 2 : ℝ) * Real.exp 1 * Real.log (Real.exp 1) := by
  refine ⟨?_, by rw [Real.log_exp]; linarith [Real.exp_pos 1]⟩
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (Real.exp_pos 1),
    div_one, Real.log_exp, mul_one]

/-- At `α = 1 / 4` and `x = 2`, the interval integral `∫ y in 1..2, 2 * y ^ (1 / (1 / 4) - 2)`
equals `14 / 3`, whereas `∫ y in 1..2, 2 * y ^ (1 / (1 / 4) - 3)` equals `3`, so the two inner
integrals are unequal. -/
theorem appendix_dreic_discrepancy_lt_half :
    (∫ y in (1 : ℝ)..2, (2 : ℝ) * y ^ (1 / (1 / 4 : ℝ) - 2)) = 14 / 3 ∧
      (∫ y in (1 : ℝ)..2, (2 : ℝ) * y ^ (1 / (1 / 4 : ℝ) - 3)) = 3 ∧
      (∫ y in (1 : ℝ)..2, (2 : ℝ) * y ^ (1 / (1 / 4 : ℝ) - 2)) ≠
        (∫ y in (1 : ℝ)..2, (2 : ℝ) * y ^ (1 / (1 / 4 : ℝ) - 3)) := by
  have h1 : (∫ y in (1 : ℝ)..2, (2 : ℝ) * y ^ (1 / (1 / 4 : ℝ) - 2)) = 14 / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]; norm_num
  have h2 : (∫ y in (1 : ℝ)..2, (2 : ℝ) * y ^ (1 / (1 / 4 : ℝ) - 3)) = 3 := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end Papers.arxiv_0904_0538
