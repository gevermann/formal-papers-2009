module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_0904_0538.CesaroWeights
public import Papers.arxiv_0904_0538.DivisorBox

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multi-Index Box Partial Sums and Hyperbolic Moment Equivalences

Box prefix finsets `boxPrefixFinset`, rectangular partial sums `boxPartialSum`, and discrete
inclusion–exclusion on `Fin d → ℕ+`, together with scaling, centering, lower-power integrability,
truncated-variance summability, and hyperbolic tail-probability summability equivalences for the
$L^r (\log^+)^{d-1}$ moment condition
`Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P` (`arXiv:0904.0538v1`,
Section 1), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0538».boxPrefixFinset`,
  `Papers.«arxiv-0904.0538».boxPrefixFinset_def`,
  `Papers.«arxiv-0904.0538».mem_boxPrefixFinset_iff`,
  `Papers.«arxiv-0904.0538».card_boxPrefixFinset`,
  `Papers.«arxiv-0904.0538».boxPartialSum`,
  `Papers.«arxiv-0904.0538».boxPartialSum_def`,
  `Papers.«arxiv-0904.0538».boxPartialSum_apply`,
  `Papers.«arxiv-0904.0538».boxPartialSum_sub_const`.
* `Papers.«arxiv-0904.0538».cornerBoxSum`,
  `Papers.«arxiv-0904.0538».cornerBoxSum_def`,
  `Papers.«arxiv-0904.0538».cornerBoxSum_of_two_le`,
  `Papers.«arxiv-0904.0538».inclusion_exclusion_boxPartialSum`,
  `Papers.«arxiv-0904.0538».prodPosInt_mono`,
  `Papers.«arxiv-0904.0538».prodPosInt_const_mul`,
  `Papers.«arxiv-0904.0538».tendsto_prodPosInt_atTop`,
  `Papers.«arxiv-0904.0538».enumPNatBox`.
* `Papers.«arxiv-0904.0538».tendsto_integral_tail_rpow_zero`,
  `Papers.«arxiv-0904.0538».integrable_rpow_mul_cesaroLogPlus_const_mul_iff`,
  `Papers.«arxiv-0904.0538».integrable_rpow_mul_cesaroLogPlus_sub_const_iff`,
  `Papers.«arxiv-0904.0538».integrable_rpow_of_integrable_rpow_mul_log`,
  `Papers.«arxiv-0904.0538».integrable_of_integrable_rpow`,
  `Papers.«arxiv-0904.0538».summable_measureReal_prodPosInt_rpow_lt_iff_integrable`,
  `Papers.«arxiv-0904.0538».summable_variance_div_rpow_of_integrable`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 1):
* Box partial sums $S_{\mathbf{n}} = \sum_{\mathbf{k} \le \mathbf{n}} X_{\mathbf{k}}$, coordinate
  product $|\mathbf{n}| = \prod_{i=1}^d n_i$, and hyperbolic $L^r (\log^+)^{d-1}$ moment/tail-sum
  machinery supporting Theorem 1.3 (`\label{thmzwei}`, lines 343–356), parameterized on the
  positive orthant $\mathbb{Z}_+^d$ (`Fin d → ℕ+`, matching lines 329 and 370) for $1 \le d$ and
  $0 < r$.

## Formalization notes

* **Logarithmic exponent parenthesization in Theorem 1.3 (`\label{thmzwei}`, lines 346, 350)**:
  The compiled source prints `(\log^+|X|^{d-1})` instead of `(\log^+|X|)^{d-1}` (parenthesis
  placement typo). We formalize the outer power `(cesaroLogPlus |X₀ ω|) ^ (d - 1)` for all
  `1 ≤ d` and `0 < r` (see `ErrataCounterexamples.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Box Prefix Finsets, Partial Sums, and Inclusion–Exclusion -/

section BoxPartialSums

/-- Finite coordinatewise box prefix `{k : Fin d → ℕ+ | k ≤ n}`. -/
def boxPrefixFinset {d : ℕ} (n : Fin d → ℕ+) : Finset (Fin d → ℕ+) :=
  Fintype.piFinset fun i : Fin d ↦
    (Finset.range (n i : ℕ)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩

/-- Unfolding definition of `boxPrefixFinset`. -/
theorem boxPrefixFinset_def {d : ℕ} (n : Fin d → ℕ+) :
    boxPrefixFinset n = Fintype.piFinset fun i : Fin d ↦
      (Finset.range (n i : ℕ)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩ := by
  rfl

/-- Membership in `boxPrefixFinset n` is equivalent to `k ≤ n`. -/
@[simp, grind =]
theorem mem_boxPrefixFinset_iff {d : ℕ} {k n : Fin d → ℕ+} :
    k ∈ boxPrefixFinset n ↔ k ≤ n := by
  rw [boxPrefixFinset_def, Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨j, hj, hjk⟩ ↦ ?_, fun hki ↦ ⟨(k i : ℕ) - 1, ?_, ?_⟩⟩
  · rw [← hjk, ← PNat.coe_le_coe, Nat.succPNat_coe]
    exact Nat.succ_le_of_lt hj
  · have h1 : 1 ≤ (k i : ℕ) := (k i).pos
    have h2 : (k i : ℕ) ≤ (n i : ℕ) := (PNat.coe_le_coe _ _).mpr hki
    omega
  · exact PNat.eq (by rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel (k i).pos)

/-- Cardinality of `boxPrefixFinset n` equals `prodPosInt d n`. -/
theorem card_boxPrefixFinset {d : ℕ} (n : Fin d → ℕ+) :
    (boxPrefixFinset n).card = prodPosInt d n := by
  rw [boxPrefixFinset_def, Fintype.card_piFinset, prodPosInt_def]; simp

/-- Rectangular partial sum $\sum_{k \le n} X_k(\omega)$ over `Fin d → ℕ+`. -/
noncomputable def boxPartialSum {d : ℕ} {Ω : Type*} (X : (Fin d → ℕ+) → Ω → ℝ)
    (n : Fin d → ℕ+) (ω : Ω) : ℝ :=
  ∑ k ∈ boxPrefixFinset n, X k ω

/-- Unfolding definition of `boxPartialSum`. -/
theorem boxPartialSum_def {d : ℕ} {Ω : Type*} (X : (Fin d → ℕ+) → Ω → ℝ) :
    boxPartialSum X = fun n ω ↦ ∑ k ∈ boxPrefixFinset n, X k ω := by rfl

/-- Pointwise evaluation of `boxPartialSum`. -/
@[simp, grind =]
theorem boxPartialSum_apply {d : ℕ} {Ω : Type*} (X : (Fin d → ℕ+) → Ω → ℝ)
    (n : Fin d → ℕ+) (ω : Ω) :
    boxPartialSum X n ω = ∑ k ∈ boxPrefixFinset n, X k ω := by rfl

/-- Centering identity for `boxPartialSum`: subtracting a constant `μ` shifts the sum by
`μ * prodPosInt d n`. -/
theorem boxPartialSum_sub_const {d : ℕ} {Ω : Type*} (X : (Fin d → ℕ+) → Ω → ℝ) (μ : ℝ)
    (n : Fin d → ℕ+) (ω : Ω) :
    boxPartialSum (fun k ω' ↦ X k ω' - μ) n ω =
      boxPartialSum X n ω - μ * (prodPosInt d n : ℝ) := by
  rw [boxPartialSum_apply, boxPartialSum_apply, Finset.sum_sub_distrib, Finset.sum_const,
    card_boxPrefixFinset, nsmul_eq_mul, mul_comm]

/-- Coordinatewise order monotonicity of `prodPosInt`. -/
theorem prodPosInt_mono {d : ℕ} {k n : Fin d → ℕ+} (h : k ≤ n) :
    prodPosInt d k ≤ prodPosInt d n := by
  rw [prodPosInt_def, prodPosInt_def]
  exact Finset.prod_le_prod fun i _ ↦ (PNat.coe_le_coe _ _).mpr (h i)

/-- Homogeneous scaling of `prodPosInt` under coordinatewise multiplication by `K : ℕ+`. -/
theorem prodPosInt_const_mul {d : ℕ} (K : ℕ+) (k : Fin d → ℕ+) :
    prodPosInt d (fun i ↦ K * k i) = (K : ℕ) ^ d * prodPosInt d k := by
  simp only [prodPosInt_def, PNat.mul_coe, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d`, the coordinate product `prodPosInt d n` tends to infinity along `atTop`. -/
theorem tendsto_prodPosInt_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (prodPosInt d) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun _ ↦ M.succPNat, fun n hn ↦ ?_⟩
  have h1 : M ≤ (n i₀ : ℕ) := by
    have := (PNat.coe_le_coe _ _).mpr (hn i₀)
    rw [Nat.succPNat_coe] at this; omega
  have h2 : (n i₀ : ℕ) ≤ prodPosInt d n := by
    rw [prodPosInt_def]
    exact Finset.single_le_prod (fun j _ ↦ Nat.succ_le_of_lt (n j).pos) (Finset.mem_univ i₀)
  exact h1.trans h2

/-- Bijection between `ℕ` and the positive integer lattice `Fin d → ℕ+` when `1 ≤ d`. -/
noncomputable def enumPNatBox {d : ℕ} (hd : 1 ≤ d) : ℕ ≃ (Fin d → ℕ+) :=
  let _ : Infinite (Fin d → ℕ+) :=
    Infinite.of_injective (fun m : ℕ ↦ fun _ : Fin d ↦ m.succPNat)
      fun _ _ h ↦ Nat.succPNat_injective (congrFun h ⟨0, hd⟩)
  let _ : Encodable (Fin d → ℕ+) := Encodable.ofCountable (Fin d → ℕ+)
  let _ : Denumerable (Fin d → ℕ+) := Denumerable.ofEncodableOfInfinite (Fin d → ℕ+)
  (Denumerable.eqv (Fin d → ℕ+)).symm

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ s ∈ A.powerset, (-1 : ℝ) ^ s.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 : (∑ s ∈ A.powerset, (-1 : ℝ) ^ (insert a s).card) =
          -∑ s ∈ A.powerset, (-1 : ℝ) ^ s.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_powerset.mp hs hm)), pow_succ]
        ring
      rw [h1, add_neg_cancel]; simp [Finset.insert_ne_empty]
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : a ∉ s₁ := fun hm ↦ ha (Finset.mem_powerset.mp hs₁ hm)
      have h2 : a ∉ s₂ := fun hm ↦ ha (Finset.mem_powerset.mp hs₂ hm)
      have := congrArg (fun t ↦ t.erase a) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    · rw [Finset.disjoint_left]
      intro s hs hmem
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ha (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))

/-- Shifted box sum at the corner indexed by `s ⊆ Fin d`, vanishing when `n i = 1` for some
`i ∈ s`. -/
noncomputable def cornerBoxSum {d : ℕ} (f : (Fin d → ℕ+) → ℝ) (n : Fin d → ℕ+)
    (s : Finset (Fin d)) : ℝ :=
  if ∀ i ∈ s, 2 ≤ (n i : ℕ) then
    ∑ k ∈ boxPrefixFinset (fun i ↦ if i ∈ s then ((n i : ℕ) - 2).succPNat else n i), f k
  else 0

/-- Unfolding definition of `cornerBoxSum`. -/
theorem cornerBoxSum_def {d : ℕ} (f : (Fin d → ℕ+) → ℝ) (n : Fin d → ℕ+)
    (s : Finset (Fin d)) :
    cornerBoxSum f n s =
      if ∀ i ∈ s, 2 ≤ (n i : ℕ) then
        ∑ k ∈ boxPrefixFinset (fun i ↦ if i ∈ s then ((n i : ℕ) - 2).succPNat else n i), f k
      else 0 := by
  rfl

/-- Evaluation of `cornerBoxSum` when every coordinate in `s` is at least `2`. -/
theorem cornerBoxSum_of_two_le {d : ℕ} (f : (Fin d → ℕ+) → ℝ) (n : Fin d → ℕ+)
    (s : Finset (Fin d)) (h : ∀ i ∈ s, 2 ≤ (n i : ℕ)) :
    cornerBoxSum f n s =
      ∑ k ∈ boxPrefixFinset (fun i ↦ if i ∈ s then ((n i : ℕ) - 2).succPNat else n i), f k := by
  rw [cornerBoxSum_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]

/-- Discrete inclusion–exclusion recovering `f n` from shifted rectangular sums `cornerBoxSum`. -/
theorem inclusion_exclusion_boxPartialSum {d : ℕ} (f : (Fin d → ℕ+) → ℝ)
    (n : Fin d → ℕ+) :
    (∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * cornerBoxSum f n s) = f n := by
  classical
  have hrew : ∀ s : Finset (Fin d), (-1 : ℝ) ^ s.card * cornerBoxSum f n s =
      ∑ k ∈ boxPrefixFinset n,
        if ∀ i ∈ s, (k i : ℕ) < (n i : ℕ) then (-1 : ℝ) ^ s.card * f k else 0 := by
    intro s
    rw [cornerBoxSum_def]
    split_ifs with hs
    · rw [Finset.mul_sum]
      let m : Fin d → ℕ+ := fun i ↦ if i ∈ s then ((n i : ℕ) - 2).succPNat else n i
      have hsub : boxPrefixFinset m =
          (boxPrefixFinset n).filter fun k ↦ ∀ i ∈ s, (k i : ℕ) < (n i : ℕ) := by
        ext k
        simp only [mem_boxPrefixFinset_iff, Finset.mem_filter]
        refine ⟨fun hk ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hkn, hlt⟩ i ↦ ?_⟩
        · have hki : (k i : ℕ) ≤ (m i : ℕ) := (PNat.coe_le_coe _ _).mpr (hk i)
          by_cases hi : i ∈ s
          · have hm : (m i : ℕ) = (n i : ℕ) - 2 + 1 := by simp [m, hi]
            have := hs i hi
            exact (PNat.coe_le_coe _ _).mp (by omega)
          · have hm : (m i : ℕ) = (n i : ℕ) := by simp [m, hi]
            exact (PNat.coe_le_coe _ _).mp (by omega)
        · have hki : (k i : ℕ) ≤ (m i : ℕ) := (PNat.coe_le_coe _ _).mpr (hk i)
          have hm : (m i : ℕ) = (n i : ℕ) - 2 + 1 := by simp [m, hi]
          have := hs i hi; omega
        · by_cases hi : i ∈ s
          · have hm : (m i : ℕ) = (n i : ℕ) - 2 + 1 := by simp [m, hi]
            have := hs i hi; have := hlt i hi
            exact (PNat.coe_le_coe _ _).mp (by omega)
          · have hm : (m i : ℕ) = (n i : ℕ) := by simp [m, hi]
            have := (PNat.coe_le_coe _ _).mpr (hkn i)
            exact (PNat.coe_le_coe _ _).mp (by omega)
      rw [hsub, Finset.sum_filter]
    · rw [mul_zero]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hlt ↦ (hs fun i hi ↦ ?_).elim
      have := (k i).pos; have := hlt i hi; omega
  simp_rw [hrew]; rw [Finset.sum_comm]
  have hinner : ∀ k ∈ boxPrefixFinset n,
      (∑ s : Finset (Fin d),
        if ∀ i ∈ s, (k i : ℕ) < (n i : ℕ) then (-1 : ℝ) ^ s.card * f k else 0) =
      if k = n then f k else 0 := by
    intro k hk
    let A : Finset (Fin d) := Finset.univ.filter fun i ↦ (k i : ℕ) < (n i : ℕ)
    have hfilt : (Finset.univ.filter fun s : Finset (Fin d) ↦ ∀ i ∈ s, (k i : ℕ) < (n i : ℕ)) =
        A.powerset := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, A]
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_powerset_neg_one_pow]
    have hA : A = ∅ ↔ k = n := by
      rw [Finset.eq_empty_iff_forall_notMem]
      have hle := mem_boxPrefixFinset_iff.mp hk
      refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i hi ↦ ?_⟩
      · have hi_not := h i
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
        exact PNat.eq (le_antisymm ((PNat.coe_le_coe _ _).mpr (hle i)) hi_not)
      · subst h; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.false
    simp [hA]
  rw [Finset.sum_congr rfl hinner]; simp

end BoxPartialSums

/-! ### 2. Moment, Tail-Integral, and Scaling Equivalences -/

section MomentEquivalence

/-- Under integrability of `|X₀|^r`, the truncated tail integrals `∫_{|X₀| > R} |X₀|^r dP` tend
to zero as `R → ∞`. -/
theorem tendsto_integral_tail_rpow_zero {r : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hint : Integrable (fun ω ↦ |X₀ ω| ^ r) P) :
    Tendsto (fun R : ℕ ↦ ∫ ω, (if (R : ℝ) < |X₀ ω| then |X₀ ω| ^ r else 0) ∂P) atTop (𝓝 0) := by
  have hf_meas : ∀ R : ℕ,
      AEStronglyMeasurable (fun ω ↦ if (R : ℝ) < |X₀ ω| then |X₀ ω| ^ r else 0) P := fun R ↦
    (Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hX₀))
      ((continuous_abs.measurable.comp hX₀).pow_const r)
      (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (fun ω ↦ |X₀ ω| ^ r) hf_meas hint
    (fun R ↦ .of_forall fun ω ↦ by
      have hnn : 0 ≤ if (R : ℝ) < |X₀ ω| then |X₀ ω| ^ r else 0 := by
        split_ifs
        · exact Real.rpow_nonneg (abs_nonneg _) r
        · exact le_rfl
      rw [Real.norm_of_nonneg hnn]
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (abs_nonneg _) r)
    (.of_forall fun ω ↦ tendsto_const_nhds.congr' <| by
      obtain ⟨N, hN⟩ := exists_nat_gt |X₀ ω|
      filter_upwards [Ici_mem_atTop N] with R hR
      have hle : |X₀ ω| ≤ (R : ℝ) := hN.le.trans (Nat.cast_le.mpr hR)
      exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hle.not_gt).symm)
  simpa using h

private lemma cesaroLogPlus_rpow_inv_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    cesaroLogPlus x ≤ max (1 / r) 1 * cesaroLogPlus (x ^ r) := by
  rcases hx.eq_or_lt with rfl | _
  · rw [Real.zero_rpow hr.ne', cesaroLogPlus_zero, mul_one]; exact le_max_right _ _
  · have h := cesaroLogPlus_rpow_le (x := x ^ r) (r := 1 / r) (Real.rpow_nonneg hx r)
      (one_div_nonneg.mpr hr.le)
    rw [one_div] at h ⊢; rwa [Real.rpow_rpow_inv hx hr.ne'] at h

private lemma integrable_rpow_mul_cesaroLogPlus_const_mul {d : ℕ} {r c : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → ℝ} (hr0 : 0 < r) (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P) :
    Integrable (fun ω ↦ |c * X₀ ω| ^ r * (cesaroLogPlus |c * X₀ ω|) ^ (d - 1)) P := by
  let C : ℝ := |c| ^ r * (cesaroLogPlus |c| + 1) ^ (d - 1)
  have hcont : Continuous fun x : ℝ ↦ |c * x| ^ r * (cesaroLogPlus |c * x|) ^ (d - 1) :=
    ((continuous_abs.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr hr0.le).mul
      ((continuous_cesaroLogPlus.comp
        (continuous_abs.comp (continuous_const.mul continuous_id))).pow (d - 1))
  refine (hmom.const_mul C).mono' (hcont.measurable.comp_aemeasurable hX₀).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
    (pow_nonneg (cesaroLogPlus_nonneg _) _)), abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have h2 : (cesaroLogPlus (|c| * |X₀ ω|)) ^ (d - 1) ≤
      (cesaroLogPlus |c| + 1) ^ (d - 1) * (cesaroLogPlus |X₀ ω|) ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
      (cesaroLogPlus_const_mul_le (abs_nonneg c) (abs_nonneg _)) _
  calc |c| ^ r * |X₀ ω| ^ r * (cesaroLogPlus (|c| * |X₀ ω|)) ^ (d - 1)
      ≤ (|c| ^ r * |X₀ ω| ^ r) *
          ((cesaroLogPlus |c| + 1) ^ (d - 1) * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * (|X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) := by dsimp [C]; ring

/-- Nonzero scalar invariance of the $L^r (\log^+)^{d-1}$ moment condition. -/
theorem integrable_rpow_mul_cesaroLogPlus_const_mul_iff {d : ℕ} {r c : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → ℝ} (hr0 : 0 < r) (hc : c ≠ 0)
    (hX₀ : AEMeasurable X₀ P) :
    Integrable (fun ω ↦ |c * X₀ ω| ^ r * (cesaroLogPlus |c * X₀ ω|) ^ (d - 1)) P ↔
      Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P :=
  ⟨fun h ↦ (integrable_rpow_mul_cesaroLogPlus_const_mul (c := c⁻¹) hr0 (hX₀.const_mul c) h).congr
      (.of_forall fun ω ↦ by simp [inv_mul_cancel_left₀ hc]),
    integrable_rpow_mul_cesaroLogPlus_const_mul hr0 hX₀⟩

private lemma integrable_rpow_mul_cesaroLogPlus_sub_const {d : ℕ} {r μ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → ℝ} (hr0 : 0 < r)
    (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P) :
    Integrable (fun ω ↦ |X₀ ω - μ| ^ r * (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1)) P := by
  let K : ℝ := 1 + |μ|
  let C₁ : ℝ := K ^ r * (cesaroLogPlus K) ^ (d - 1)
  let C₂ : ℝ := K ^ r * (cesaroLogPlus K + 1) ^ (d - 1)
  have hK : 0 ≤ K := by positivity
  have hcont : Continuous fun x : ℝ ↦ |x - μ| ^ r * (cesaroLogPlus |x - μ|) ^ (d - 1) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hr0.le).mul
      ((continuous_cesaroLogPlus.comp
        (continuous_abs.comp (continuous_id.sub continuous_const))).pow (d - 1))
  refine ((integrable_const C₁).add (hmom.const_mul C₂)).mono'
    (hcont.measurable.comp_aemeasurable hX₀).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
    (pow_nonneg (cesaroLogPlus_nonneg _) _))]
  dsimp only [Pi.add_apply]
  have hC₁ : 0 ≤ C₁ := mul_nonneg (Real.rpow_nonneg hK r) (pow_nonneg (cesaroLogPlus_nonneg K) _)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (Real.rpow_nonneg hK r)
    (pow_nonneg (add_nonneg (cesaroLogPlus_nonneg _) zero_le_one) _)
  by_cases hx : |X₀ ω| ≤ 1
  · have hsub : |X₀ ω - μ| ≤ K := (abs_sub _ _).trans (by linarith)
    have hle : |X₀ ω - μ| ^ r * (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1) ≤ C₁ :=
      mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hsub hr0.le)
        (pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
          (cesaroLogPlus_le_cesaroLogPlus (abs_nonneg _) hsub) _)
        (pow_nonneg (cesaroLogPlus_nonneg _) _) (Real.rpow_nonneg hK r)
    have hnn : 0 ≤ C₂ * (|X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) :=
      mul_nonneg hC₂ (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
        (pow_nonneg (cesaroLogPlus_nonneg _) _))
    linarith
  · push Not at hx
    have hsub : |X₀ ω - μ| ≤ K * |X₀ ω| := by
      have := abs_sub (X₀ ω) μ; dsimp [K]; nlinarith [abs_nonneg μ]
    have hp1 : |X₀ ω - μ| ^ r ≤ K ^ r * |X₀ ω| ^ r := by
      rw [← Real.mul_rpow hK (abs_nonneg _)]; exact Real.rpow_le_rpow (abs_nonneg _) hsub hr0.le
    have hp2 : (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1) ≤
        (cesaroLogPlus K + 1) ^ (d - 1) * (cesaroLogPlus |X₀ ω|) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
        ((cesaroLogPlus_le_cesaroLogPlus (abs_nonneg _) hsub).trans
          (cesaroLogPlus_const_mul_le hK (abs_nonneg _))) _
    have hle : |X₀ ω - μ| ^ r * (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1) ≤
        C₂ * (|X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) := by
      calc |X₀ ω - μ| ^ r * (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1)
          ≤ (K ^ r * |X₀ ω| ^ r) *
              ((cesaroLogPlus K + 1) ^ (d - 1) * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) :=
            mul_le_mul hp1 hp2 (pow_nonneg (cesaroLogPlus_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hK r) (Real.rpow_nonneg (abs_nonneg _) r))
        _ = C₂ * (|X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) := by dsimp [C₂]; ring
    linarith

/-- Translation invariance of the $L^r (\log^+)^{d-1}$ moment condition on a finite measure
space. -/
theorem integrable_rpow_mul_cesaroLogPlus_sub_const_iff {d : ℕ} {r μ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → ℝ} (hr0 : 0 < r)
    (hX₀ : AEMeasurable X₀ P) :
    Integrable (fun ω ↦ |X₀ ω - μ| ^ r * (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1)) P ↔
      Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P :=
  ⟨fun h ↦ by
      simpa only [sub_neg_eq_add, sub_add_cancel] using
        integrable_rpow_mul_cesaroLogPlus_sub_const (μ := -μ) hr0 (hX₀.sub_const μ) h,
    integrable_rpow_mul_cesaroLogPlus_sub_const hr0 hX₀⟩

/-- Integrability of `|X₀|^r * (cesaroLogPlus |X₀|)^(d - 1)` implies integrability of `|X₀|^r`. -/
theorem integrable_rpow_of_integrable_rpow_mul_log {d : ℕ} {r : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → ℝ} (hr0 : 0 < r) (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P) :
    Integrable (fun ω ↦ |X₀ ω| ^ r) P := by
  refine hmom.mono' (((continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le).measurable.comp_aemeasurable
    hX₀).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) r)
    (one_le_pow₀ (one_le_cesaroLogPlus _))

/-- On a finite measure space, integrability of `|X₀|^r` with `1 ≤ r` implies integrability of
`X₀`. -/
theorem integrable_of_integrable_rpow {r : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → ℝ} (hr1 : 1 ≤ r) (hX₀ : AEMeasurable X₀ P)
    (hint : Integrable (fun ω ↦ |X₀ ω| ^ r) P) : Integrable X₀ P := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' hX₀.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  by_cases h1 : |X₀ ω| ≤ 1
  · linarith [Real.rpow_nonneg (abs_nonneg (X₀ ω)) r]
  · push Not at h1
    have hpow : |X₀ ω| ≤ |X₀ ω| ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1.le hr1
    linarith

private lemma divisor_count_lt_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₂ C₁ C₀ : ℝ, 0 < c₂ ∧ 0 < C₁ ∧ 0 ≤ C₀ ∧
      ∀ y : ℝ, 0 ≤ y →
        let F : Finset (Fin d → ℕ+) :=
          (boxLeFinset d ⌊y⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < y
        c₂ * y * (cesaroLogPlus y) ^ (d - 1) ≤ (F.card : ℝ) + C₀ ∧
          (F.card : ℝ) ≤ C₁ * y * (cesaroLogPlus y) ^ (d - 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := card_boxLeFinset_le hd
  obtain ⟨c, hc_pos, M₀, _, hc⟩ := exists_pos_le_card_boxLeFinset hd
  let Y₀ : ℝ := max (2 * (M₀ : ℝ) + 2) 16
  let C₀ : ℝ := Y₀ * (cesaroLogPlus Y₀) ^ (d - 1)
  let c₂ : ℝ := min (c / (4 * (2 : ℝ) ^ (d - 1))) 1
  refine ⟨c₂, C₁, C₀, lt_min (div_pos hc_pos (by positivity)) zero_lt_one, hC₁_pos,
    mul_nonneg (by positivity) (pow_nonneg (cesaroLogPlus_nonneg _) _), fun y hy ↦ ⟨?_, ?_⟩⟩
  · by_cases hy0 : y < Y₀
    · have hle1 : y * (cesaroLogPlus y) ^ (d - 1) ≤ C₀ :=
        mul_le_mul hy0.le (pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
          (cesaroLogPlus_le_cesaroLogPlus hy hy0.le) _)
          (pow_nonneg (cesaroLogPlus_nonneg _) _) (by positivity)
      have hle2 : c₂ * (y * (cesaroLogPlus y) ^ (d - 1)) ≤ y * (cesaroLogPlus y) ^ (d - 1) :=
        mul_le_of_le_one_left (mul_nonneg hy (pow_nonneg (cesaroLogPlus_nonneg _) _))
          (min_le_right _ _)
      linarith [Nat.cast_nonneg (α := ℝ)
        ((boxLeFinset d ⌊y⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < y).card]
    · push Not at hy0
      have hy_16 : 16 ≤ y := (le_max_right _ _).trans hy0
      have hy_M0 : 2 * (M₀ : ℝ) + 2 ≤ y := (le_max_left _ _).trans hy0
      let M : ℕ := ⌊y / 2⌋₊
      have hM_ge : M₀ ≤ M := Nat.le_floor (by linarith)
      have hM_lb : y / 4 ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (y / 2)]
      have hcard_mono : (boxLeFinset d M).card ≤
          ((boxLeFinset d ⌊y⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < y).card :=
        Finset.card_le_card fun k hk ↦ by
          rw [mem_boxLeFinset_iff] at hk
          have hlt : (prodPosInt d k : ℝ) < y :=
            (Nat.cast_le.mpr hk).trans_lt ((Nat.floor_le (by linarith)).trans_lt (by linarith))
          exact Finset.mem_filter.mpr
            ⟨mem_boxLeFinset_iff.mpr (hk.trans (Nat.floor_mono (by linarith))), hlt⟩
      have hlog_lb : (1 / 2 : ℝ) * cesaroLogPlus y ≤ max (Real.log (M : ℝ)) 1 := by
        have hlogM := Real.log_le_log (by linarith : (0 : ℝ) < y / 4) hM_lb
        have hlog16 : Real.log ((4 : ℝ) ^ 2) ≤ Real.log y :=
          Real.log_le_log (by norm_num) (by norm_num; linarith)
        rw [Real.log_pow, Nat.cast_ofNat] at hlog16
        rw [Real.log_div (by linarith) (by norm_num)] at hlogM
        rw [cesaroLogPlus_def]
        rcases le_total (Real.log y) 1 with hle | hle
        · rw [max_eq_right hle]
          exact (by norm_num : (1 / 2 : ℝ) * 1 ≤ 1).trans (le_max_right _ _)
        · rw [max_eq_left hle]
          exact (by linarith : (1 / 2 : ℝ) * Real.log y ≤ Real.log (M : ℝ)).trans
            (le_max_left _ _)
      have hcalc : c₂ * y * (cesaroLogPlus y) ^ (d - 1) ≤
          c * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (d - 1) := by
        have hc2_le : c₂ ≤ c / (4 * (2 : ℝ) ^ (d - 1)) := min_le_left _ _
        have hlog_nn : 0 ≤ (cesaroLogPlus y) ^ (d - 1) := pow_nonneg (cesaroLogPlus_nonneg _) _
        have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * cesaroLogPlus y :=
          mul_nonneg (by norm_num) (cesaroLogPlus_nonneg _)
        calc c₂ * y * (cesaroLogPlus y) ^ (d - 1)
            ≤ (c / (4 * (2 : ℝ) ^ (d - 1))) * y * (cesaroLogPlus y) ^ (d - 1) := by gcongr
          _ = c * (y / 4) * ((1 / 2 : ℝ) * cesaroLogPlus y) ^ (d - 1) := by
              rw [mul_pow, one_div, inv_pow]; field_simp
          _ ≤ c * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (d - 1) := by gcongr
      linarith [hc M hM_ge, show ((boxLeFinset d M).card : ℝ) ≤
        (((boxLeFinset d ⌊y⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < y).card : ℝ) from
          Nat.cast_le.mpr hcard_mono,
        show (0 : ℝ) ≤ C₀ from mul_nonneg (by positivity) (pow_nonneg (cesaroLogPlus_nonneg _) _)]
  · by_cases hy1 : y ≤ 1
    · have hempty : ((boxLeFinset d ⌊y⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < y) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
          have hlt := (Finset.mem_filter.mp hk).2
          have h1 : (1 : ℝ) ≤ (prodPosInt d k : ℝ) := by exact_mod_cast one_le_prodPosInt d k
          linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hC₁_pos.le hy) (pow_nonneg (cesaroLogPlus_nonneg _) _)
    · push Not at hy1
      have hfl_ge1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hy1.le)
      have hlog_le : max (Real.log (⌊y⌋₊ : ℝ)) 1 ≤ cesaroLogPlus y := by
        rw [cesaroLogPlus_def]
        exact max_le_max_right 1 (Real.log_le_log (Nat.cast_pos.mpr hfl_ge1) (Nat.floor_le hy))
      calc (((boxLeFinset d ⌊y⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < y).card : ℝ)
          ≤ (boxLeFinset d ⌊y⌋₊).card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ ≤ C₁ * (⌊y⌋₊ : ℝ) * (max (Real.log (⌊y⌋₊ : ℝ)) 1) ^ (d - 1) := hC₁ ⌊y⌋₊ hfl_ge1
        _ ≤ C₁ * y * (cesaroLogPlus y) ^ (d - 1) := by
            have := Nat.floor_le hy
            have : 0 ≤ max (Real.log (⌊y⌋₊ : ℝ)) 1 := zero_le_one.trans (le_max_right _ _)
            gcongr

private lemma rpow_div_lt_iff_lt_rpow {m : ℕ} {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (m : ℝ) ^ (1 / r) < x ↔ (m : ℝ) < x ^ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg m) _) h hr
    rwa [← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_cancel hr.ne', Real.rpow_one] at hpow
  · rw [one_div]
    have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg m) h (inv_pos.mpr hr)
    rwa [Real.rpow_rpow_inv hx hr.ne'] at hpow

/-- Hyperbolic tail-probability summability characterization of the $L^r (\log^+)^{d-1}$ moment
condition: for `1 ≤ d` and `0 < r`, `∑_k P(|X₀| > (prodPosInt d k)^(1/r)) < ∞` if and only if
`|X₀|^r * (cesaroLogPlus |X₀|)^(d - 1)` is integrable. -/
theorem summable_measureReal_prodPosInt_rpow_lt_iff_integrable {d : ℕ} {r : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r) (hX₀ : AEMeasurable X₀ P) :
    Summable (fun k : Fin d → ℕ+ ↦ P.real {ω | (prodPosInt d k : ℝ) ^ (1 / r) < |X₀ ω|}) ↔
      Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P := by
  let X₀' : Ω → ℝ := hX₀.mk X₀
  have hX₀'_meas : Measurable X₀' := hX₀.measurable_mk
  have hX₀'_ae : X₀' =ᵐ[P] X₀ := hX₀.ae_eq_mk.symm
  rw [show (fun k : Fin d → ℕ+ ↦ P.real {ω | (prodPosInt d k : ℝ) ^ (1 / r) < |X₀ ω|}) =
      fun k ↦ P.real {ω | (prodPosInt d k : ℝ) ^ (1 / r) < |X₀' ω|} from funext fun k ↦
        measureReal_congr (by filter_upwards [hX₀'_ae] with ω hω; simp only [hω]),
    ← integrable_congr (f := fun ω ↦ |X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1))
      (by filter_upwards [hX₀'_ae] with ω hω; rw [hω])]
  let E : (Fin d → ℕ+) → Set Ω := fun k ↦ {ω | (prodPosInt d k : ℝ) ^ (1 / r) < |X₀' ω|}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX₀'_meas)
  rw [← tsum_measure_ne_top_iff_summable_measureReal E]
  let F : Ω → Finset (Fin d → ℕ+) := fun ω ↦
    (boxLeFinset d ⌊|X₀' ω| ^ r⌋₊).filter fun k ↦ (prodPosInt d k : ℝ) < |X₀' ω| ^ r
  have hmem_F : ∀ ω k, ω ∈ E k ↔ k ∈ F ω := fun ω k ↦ by
    simp only [E, F, mem_ofPred_eq, Finset.mem_filter, mem_boxLeFinset_iff,
      rpow_div_lt_iff_lt_rpow hr0 (abs_nonneg _)]
    exact ⟨fun h ↦ ⟨Nat.le_floor h.le, h⟩, fun h ↦ h.2⟩
  have hint_eq : (∑' k : Fin d → ℕ+, P (E k)) = ∫⁻ ω, ((F ω).card : ℝ≥0∞) ∂P := by
    simp_rw [← lintegral_indicator_one (hE_meas _)]
    rw [← lintegral_tsum (f := fun k a ↦ (E k).indicator (1 : Ω → ℝ≥0∞) a)
      fun k ↦ (measurable_const.indicator (hE_meas k)).aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    rw [tsum_eq_sum (s := F ω) fun k hk ↦ Set.indicator_of_notMem ((hmem_F ω k).not.mpr hk) _]
    refine (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun k hk ↦ ?_).trans (by simp)
    rw [Set.indicator_of_mem ((hmem_F ω k).mpr hk), Pi.one_apply]
  obtain ⟨c₂, C₁, C₀, hc₂_pos, hC₁_pos, hC₀_nn, hbounds⟩ := divisor_count_lt_bounds hd
  let h : Ω → ℝ := fun ω ↦ |X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1)
  have hh_meas : Measurable h :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le).mul
      ((continuous_cesaroLogPlus.comp continuous_abs).pow (d - 1))).measurable.comp hX₀'_meas
  have hh_nn : ∀ ω, 0 ≤ h ω := fun ω ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (pow_nonneg (cesaroLogPlus_nonneg _) _)
  let A₁ : ℝ := C₁ * (max r 1) ^ (d - 1)
  let A₂ : ℝ := c₂ / (max (1 / r) 1) ^ (d - 1)
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hF_le : ∀ ω, ((F ω).card : ℝ≥0∞) ≤ ENNReal.ofReal A₁ * ENNReal.ofReal (h ω) := fun ω ↦ by
    have hb := (hbounds (|X₀' ω| ^ r) (Real.rpow_nonneg (abs_nonneg _) r)).2
    have hlog1 : (cesaroLogPlus (|X₀' ω| ^ r)) ^ (d - 1) ≤
        (max r 1) ^ (d - 1) * (cesaroLogPlus |X₀' ω|) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
        (cesaroLogPlus_rpow_le (abs_nonneg _) hr0.le) _
    have hreal : ((F ω).card : ℝ) ≤ A₁ * h ω := by
      calc ((F ω).card : ℝ)
          ≤ C₁ * |X₀' ω| ^ r * (cesaroLogPlus (|X₀' ω| ^ r)) ^ (d - 1) := hb
        _ ≤ C₁ * |X₀' ω| ^ r * ((max r 1) ^ (d - 1) * (cesaroLogPlus |X₀' ω|) ^ (d - 1)) := by
            gcongr
        _ = A₁ * h ω := by dsimp [A₁, h]; ring
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hA₁_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal
  have hh_le : ∀ ω, ENNReal.ofReal A₂ * ENNReal.ofReal (h ω) ≤
      ((F ω).card : ℝ≥0∞) + ENNReal.ofReal C₀ := fun ω ↦ by
    have hb := (hbounds (|X₀' ω| ^ r) (Real.rpow_nonneg (abs_nonneg _) r)).1
    have hK₂_pos : 0 < (max (1 / r) 1) ^ (d - 1) := by positivity
    have hlog2 : (cesaroLogPlus |X₀' ω|) ^ (d - 1) ≤
        (max (1 / r) 1) ^ (d - 1) * (cesaroLogPlus (|X₀' ω| ^ r)) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
        (cesaroLogPlus_rpow_inv_le (abs_nonneg _) hr0) _
    have hreal : A₂ * h ω ≤ ((F ω).card : ℝ) + C₀ := by
      calc A₂ * h ω
          = (c₂ / (max (1 / r) 1) ^ (d - 1)) * |X₀' ω| ^ r *
              (cesaroLogPlus |X₀' ω|) ^ (d - 1) := by
            dsimp [A₂, h]; ring
        _ ≤ (c₂ / (max (1 / r) 1) ^ (d - 1)) * |X₀' ω| ^ r *
              ((max (1 / r) 1) ^ (d - 1) * (cesaroLogPlus (|X₀' ω| ^ r)) ^ (d - 1)) := by gcongr
        _ = c₂ * |X₀' ω| ^ r * (cesaroLogPlus (|X₀' ω| ^ r)) ^ (d - 1) := by
            field_simp [hK₂_pos.ne']
        _ ≤ ((F ω).card : ℝ) + C₀ := hb
    rw [← ENNReal.ofReal_mul hA₂_pos.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) hC₀_nn]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [hint_eq, ← lintegral_ofReal_ne_top_iff_integrable hh_meas.aestronglyMeasurable
    (.of_forall hh_nn)]
  refine ⟨fun hfin htop ↦ ?_, fun hfin ↦ ?_⟩
  · have hlint : ENNReal.ofReal A₂ * ∫⁻ ω, ENNReal.ofReal (h ω) ∂P ≤
        (∫⁻ ω, ((F ω).card : ℝ≥0∞) ∂P) + ENNReal.ofReal C₀ := by
      rw [← lintegral_const_mul _ hh_meas.ennreal_ofReal]
      exact (lintegral_mono hh_le).trans_eq (by rw [lintegral_add_right _ measurable_const]; simp)
    have hlt := lt_of_le_of_lt hlint
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA₂_pos).ne'] at hlt
    exact lt_irrefl ∞ hlt
  · have hlint : ∫⁻ ω, ((F ω).card : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal A₁ * ∫⁻ ω, ENNReal.ofReal (h ω) ∂P := by
      rw [← lintegral_const_mul _ hh_meas.ennreal_ofReal]; exact lintegral_mono hF_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hlint

private lemma integral_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  let μ : ℝ := ∫ ω', f ω' ∂P
  have hf_int := hf.integrable one_le_two
  have hf_sq := hf.integrable_sq
  have hid : (fun ω ↦ (f ω - μ) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * μ) * f ω) + μ ^ 2 := by
    ext ω; ring
  rw [hid,
    integral_add (f := fun ω ↦ f ω ^ 2 - (2 * μ) * f ω) (g := fun _ ↦ μ ^ 2)
      (hf_sq.sub (hf_int.const_mul (2 * μ))) (integrable_const _),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ (2 * μ) * f ω)
      hf_sq (hf_int.const_mul (2 * μ)),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
  nlinarith

/-- Hyperbolic truncated-variance summability under the $L^r (\log^+)^{d-1}$ moment condition for
`1 ≤ d` and `0 < r < 2`. -/
theorem summable_variance_div_rpow_of_integrable {d : ℕ} {r : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r) (hr2 : r < 2) (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P) :
    Summable (fun k : Fin d → ℕ+ ↦
      (∫ ω, ((if |X₀ ω| ≤ (prodPosInt d k : ℝ) ^ (1 / r) then X₀ ω else 0) -
        ∫ ω', (if |X₀ ω'| ≤ (prodPosInt d k : ℝ) ^ (1 / r) then X₀ ω' else 0) ∂P) ^ 2 ∂P) /
        (prodPosInt d k : ℝ) ^ (2 / r)) := by
  let X₀' : Ω → ℝ := hX₀.mk X₀
  have hX₀'_meas : Measurable X₀' := hX₀.measurable_mk
  have hX₀'_ae : X₀' =ᵐ[P] X₀ := hX₀.ae_eq_mk.symm
  have hmom' : Integrable (fun ω ↦ |X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1)) P :=
    hmom.congr (by filter_upwards [hX₀'_ae.symm] with ω hω; rw [hω])
  let a : (Fin d → ℕ+) → ℝ := fun k ↦ (prodPosInt d k : ℝ) ^ (1 / r)
  let Y₀ : (Fin d → ℕ+) → Ω → ℝ := fun k ω ↦ if |X₀' ω| ≤ a k then X₀' ω else 0
  let g : (Fin d → ℕ+) → Ω → ℝ :=
    fun k ω ↦ if |X₀' ω| ≤ a k then |X₀' ω| ^ 2 / (prodPosInt d k : ℝ) ^ (2 / r) else 0
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (prodPosInt_pos d k)) _
  have hY₀_meas : ∀ k, Measurable (Y₀ k) := fun k ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hX₀'_meas) measurable_const)
      hX₀'_meas (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hX₀'_meas) measurable_const)
      (((continuous_abs.measurable.comp hX₀'_meas).pow_const 2).div_const _)
      (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))
  have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦ by
    dsimp [g]; split_ifs
    · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  have hp_gt1 : 1 < 2 / r := by rw [one_lt_div hr0]; exact hr2
  obtain ⟨C, hC_pos, hC⟩ := tsum_prodPosInt_rpow_neg_ge_le (d := d) hd hp_gt1
  have htsum_g_le : ∀ ω, (∑' k : Fin d → ℕ+, ENNReal.ofReal (g k ω)) ≤
      ENNReal.ofReal (C + C * (max r 1) ^ (d - 1) *
        (|X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1))) := by
    intro ω
    let x : ℝ := |X₀' ω|
    let u : ℝ := max (x ^ r) 1
    have hu_ge1 : 1 ≤ u := le_max_right _ _
    have hmem_iff : ∀ k : Fin d → ℕ+, x ≤ a k ↔ u ≤ (prodPosInt d k : ℝ) := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ (prodPosInt d k : ℝ) := by exact_mod_cast one_le_prodPosInt d k
      have hpow_iff : x ≤ a k ↔ x ^ r ≤ (prodPosInt d k : ℝ) := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hp := Real.rpow_le_rpow (abs_nonneg _) h hr0.le
          dsimp only [a] at hp
          rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr0.ne',
            Real.rpow_one] at hp
        · have hp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) r) h
            (one_div_nonneg.mpr hr0.le)
          rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hr0.ne'] at hp
          simpa [a, one_div] using hp
      rw [hpow_iff]; exact ⟨fun h ↦ max_le h hk1, fun h ↦ (le_max_left _ _).trans h⟩
    let S : Set (Fin d → ℕ+) := {k : Fin d → ℕ+ | u ≤ (prodPosInt d k : ℝ)}
    let term : S → ℝ := fun k ↦ (prodPosInt d k.1 : ℝ) ^ (-(2 / r))
    have hterm_sum : Summable term :=
      (summable_prodPosInt_rpow_neg (d := d) hp_gt1).comp_injective Subtype.val_injective
    have hpoint : (∑' k : Fin d → ℕ+, ENNReal.ofReal (g k ω)) =
        ENNReal.ofReal (x ^ 2 * ∑' k : S, term k) := by
      have hfac : ∀ k : Fin d → ℕ+, ENNReal.ofReal (g k ω) = ENNReal.ofReal (x ^ 2) *
          (S.indicator
            (fun k ↦ ENNReal.ofReal ((prodPosInt d k : ℝ) ^ (-(2 / r)))) k) := fun k ↦ by
        dsimp only [g, S]
        by_cases h1 : x ≤ a k
        · have h2 : u ≤ (prodPosInt d k : ℝ) := (hmem_iff k).mp h1
          rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), Set.indicator_of_mem h2,
            ← ENNReal.ofReal_mul (sq_nonneg x), Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
        · have h2 : ¬ u ≤ (prodPosInt d k : ℝ) := fun h ↦ h1 ((hmem_iff k).mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), Set.indicator_of_notMem h2,
            ENNReal.ofReal_zero, mul_zero]
      simp_rw [hfac, ENNReal.tsum_mul_left]
      rw [← tsum_subtype S (fun k ↦ ENNReal.ofReal ((prodPosInt d k : ℝ) ^ (-(2 / r)))),
        ← ENNReal.ofReal_tsum_of_nonneg (f := term) (fun _ ↦ by positivity) hterm_sum,
        ← ENNReal.ofReal_mul (sq_nonneg x)]
    rw [hpoint]
    refine ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hC u hu_ge1) (sq_nonneg x)).trans ?_)
    by_cases hx1 : x ≤ 1
    · have hu1 : u = 1 := max_eq_right (Real.rpow_le_one (abs_nonneg _) hx1 hr0.le)
      rw [hu1, Real.one_rpow, Real.log_one, max_eq_right zero_le_one, one_pow, mul_one, mul_one]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg (X₀' ω)]
      have hnn : 0 ≤ C * (max r 1) ^ (d - 1) *
          (|X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
          (pow_nonneg (cesaroLogPlus_nonneg _) _))
      nlinarith
    · push Not at hx1
      have hx_pos : 0 < x := zero_lt_one.trans hx1
      have hu_eq : u = x ^ r := max_eq_left (Real.one_lt_rpow hx1 hr0).le
      have hpow_eq : x ^ 2 * (x ^ r) ^ (1 - 2 / r) = x ^ r := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
        congr 1; field_simp [hr0.ne']; ring
      have hlog_le : (max (Real.log (x ^ r)) 1) ^ (d - 1) ≤
          (max r 1) ^ (d - 1) * (cesaroLogPlus x) ^ (d - 1) := by
        rw [← cesaroLogPlus_def, ← mul_pow]
        exact pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
          (cesaroLogPlus_rpow_le hx_pos.le hr0.le) _
      calc x ^ 2 * (C * u ^ (1 - 2 / r) * (max (Real.log u) 1) ^ (d - 1))
          = C * (x ^ 2 * (x ^ r) ^ (1 - 2 / r)) * (max (Real.log (x ^ r)) 1) ^ (d - 1) := by
              rw [hu_eq]; ring
        _ = C * x ^ r * (max (Real.log (x ^ r)) 1) ^ (d - 1) := by rw [hpow_eq]
        _ ≤ C * x ^ r * ((max r 1) ^ (d - 1) * (cesaroLogPlus x) ^ (d - 1)) := by gcongr
        _ = C * (max r 1) ^ (d - 1) * (|X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1)) := by
              dsimp [x]; ring
        _ ≤ C + C * (max r 1) ^ (d - 1) * (|X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1)) := by
              linarith
  have hRHS_ne_top : ∫⁻ ω, ENNReal.ofReal (C + C * (max r 1) ^ (d - 1) *
      (|X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1))) ∂P ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
      ((integrable_const C).add (hmom'.const_mul (C * (max r 1) ^ (d - 1)))).hasFiniteIntegral)
    dsimp only [Pi.add_apply]
    rw [Real.eNorm_of_nonneg (add_nonneg hC_pos.le (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (pow_nonneg (cesaroLogPlus_nonneg _) _))))]
  have htsum_ne_top : (∑' k : Fin d → ℕ+, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂P) ≠ ∞ := by
    rw [← lintegral_tsum fun k ↦ (hg_meas k).ennreal_ofReal.aemeasurable]
    exact ne_top_of_le_ne_top hRHS_ne_top (lintegral_mono htsum_g_le)
  have hsum_g : Summable (fun k : Fin d → ℕ+ ↦ ∫ ω, g k ω ∂P) :=
    (ENNReal.summable_toReal htsum_ne_top).congr fun k ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hg_nn k))
        (hg_meas k).aestronglyMeasurable]
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun k ↦ ?_) hsum_g
  have hcongr_Y : (fun ω ↦ if |X₀ ω| ≤ a k then X₀ ω else 0) =ᵐ[P] Y₀ k := by
    filter_upwards [hX₀'_ae] with ω hω; dsimp only [Y₀]; rw [hω]
  rw [integral_congr_ae (g := fun ω ↦ (Y₀ k ω - ∫ ω', Y₀ k ω' ∂P) ^ 2)
    (by filter_upwards [hcongr_Y] with ω hω; rw [hω, integral_congr_ae hcongr_Y])]
  have hY₀_Lp : MemLp (Y₀ k) 2 P := MemLp.of_bound (hY₀_meas k).aestronglyMeasurable (a k)
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [Y₀]; split_ifs with h <;> simp [h, (ha_pos k).le])
  refine (div_le_div_of_nonneg_right (integral_sub_mean_sq_le hY₀_Lp)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun ω ↦ by dsimp [Y₀, g]; split_ifs <;> simp [sq_abs])

end MomentEquivalence

end Papers.arxiv_0904_0538
