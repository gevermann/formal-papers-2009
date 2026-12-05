module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "Balls are Maximizers of
   the Riesz-Type Functionals with Supermodular Integrands", arXiv:0903.2821 (v1),
   https://arxiv.org/abs/0903.2821. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_2821.RieszSupermodularRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement
import PaperLib.MeasureTheory.Function.RieszRearrangementEquality

/-!
# Equality Characterization in the Two-Function Supermodular Riesz Inequality

Formalizes `[c4, Theorem 2]` (Burchard–Hajaiej 2006) as cited in Section 3
(`main.tex`, lines 254–256) of Hichem Hajaiej, *"Balls are maximizers
of the Riesz-type functionals with supermodular integrands"* (`arXiv:0903.2821v1`), proved
unconditionally from `MeasureTheory.lintegral_indicator_riesz_eq_iff`:

When `[Nontrivial E]`, `Ψ` is jointly continuous on `[0, ∞) × [0, ∞)` and strictly supermodular
(`IsStrictSupermodular Ψ`) vanishing at hyperplanes, `j` is a strict Riesz kernel
(`IsStrictRieszKernel j`), `f, g ∈ F_n` (`VanishesAtInfinity`) are not almost everywhere zero,
and `J(f^*, g^*) < ∞`, equality `J(f, g) = J(f^*, g^*)` holds if and only if there exists a
common translation vector `x₀ : E` such that `f(x) = f^*(x - x₀)` and `g(y) = g^*(y - x₀)`
almost everywhere.

## Main declarations

* `Papers.«arxiv-0903.2821».rieszFunctional_eq_schwarzRearrangement_iff`: `[c4, Theorem 2]`.

## Source correspondence

* Section 3, Part 1, lines 254–256 (`main.tex`).

## Formalization notes

The non-null hypotheses `¬ (f =ᵐ[volume] 0)` and `¬ (g =ᵐ[volume] 0)` are recorded explicitly
so that both superlevel families have positive measure and determine a common translation `x₀`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section FloorGridDiscrepancy

private lemma ofReal_finset_sum_nn {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENNReal.ofReal_add (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Floor grid index `floorDyadicIndex N u = #{i < (N+1) 2^N : dyadicPt N (i + 1) ≤ u}`. -/
private def floorDyadicIndex (N : ℕ) (u : ℝ) : ℕ :=
  ((Finset.range ((N + 1) * 2 ^ N)).filter (fun i ↦ dyadicPt N (i + 1) ≤ u)).card

private lemma filter_dyadicPt_succ_le_eq_range (N : ℕ) (u : ℝ) :
    (Finset.range ((N + 1) * 2 ^ N)).filter (fun i ↦ dyadicPt N (i + 1) ≤ u) =
      Finset.range (floorDyadicIndex N u) := by
  let S := (Finset.range ((N + 1) * 2 ^ N)).filter (fun i ↦ dyadicPt N (i + 1) ≤ u)
  have hdown : ∀ ⦃a b : ℕ⦄, b ∈ S → a ≤ b → a ∈ S := fun a b hb hab ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨hab.trans_lt hb.1, ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb.2
    · exact (dyadicPt_strictMono N (Nat.add_lt_add_right hlt 1)).le.trans hb.2
  ext k
  simp only [Finset.mem_range, floorDyadicIndex]
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ S := fun a ha ↦
      hdown hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_range] at hcard
    exact Nat.lt_of_succ_le hcard
  · intro hk
    by_contra hnot
    have hsub : S ⊆ Finset.range k := fun a ha ↦ by
      rw [Finset.mem_range]
      by_contra hge
      exact hnot (hdown ha (not_lt.mp hge))
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_range] at hcard
    exact not_lt.mpr hcard hk

/-- Lower dyadic grid approximation `Ψ_N^-(u, v)` using intervals `[g_N(i+1), ∞)`. -/
private def floorGridApprox (Ψ : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ j ∈ Finset.range ((N + 1) * 2 ^ N),
    dyadicRectDiff Ψ N i j *
      ({x : ℝ | dyadicPt N (i + 1) ≤ x}).indicator (1 : ℝ → ℝ) u *
      ({y : ℝ | dyadicPt N (j + 1) ≤ y}).indicator (1 : ℝ → ℝ) v

private lemma floorGridApprox_eq (Ψ : ℝ → ℝ → ℝ) (hvan : VanishesAtHyperplanes Ψ)
    (N : ℕ) (u v : ℝ) :
    floorGridApprox Ψ N u v =
      Ψ (dyadicPt N (floorDyadicIndex N u)) (dyadicPt N (floorDyadicIndex N v)) := by
  unfold floorGridApprox
  have h1 : ∀ i j : ℕ,
      dyadicRectDiff Ψ N i j *
        ({x : ℝ | dyadicPt N (i + 1) ≤ x}).indicator (1 : ℝ → ℝ) u *
        ({y : ℝ | dyadicPt N (j + 1) ≤ y}).indicator (1 : ℝ → ℝ) v =
      if dyadicPt N (i + 1) ≤ u then
        (if dyadicPt N (j + 1) ≤ v then dyadicRectDiff Ψ N i j else 0) else 0 := fun i j ↦ by
    by_cases hi : dyadicPt N (i + 1) ≤ u <;> by_cases hj : dyadicPt N (j + 1) ≤ v <;> simp [hi, hj]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range ((N + 1) * 2 ^ N),
        if dyadicPt N (j + 1) ≤ v then dyadicRectDiff Ψ N i j else 0) =
      ∑ j ∈ Finset.range (floorDyadicIndex N v), dyadicRectDiff Ψ N i j := fun i ↦ by
    rw [← Finset.sum_filter, filter_dyadicPt_succ_le_eq_range]
  have houter : ∀ i : ℕ,
      (∑ j ∈ Finset.range ((N + 1) * 2 ^ N),
        if dyadicPt N (i + 1) ≤ u then
          (if dyadicPt N (j + 1) ≤ v then dyadicRectDiff Ψ N i j else 0) else 0) =
      if dyadicPt N (i + 1) ≤ u then
        ∑ j ∈ Finset.range (floorDyadicIndex N v), dyadicRectDiff Ψ N i j else 0 := fun i ↦ by
    by_cases hi : dyadicPt N (i + 1) ≤ u <;> simp [hi, hinner]
  simp_rw [h1, houter]
  rw [← Finset.sum_filter, filter_dyadicPt_succ_le_eq_range]
  exact sum_dyadicRectDiff hvan N (floorDyadicIndex N u) (floorDyadicIndex N v)

private lemma floorDyadicPt_le {N : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    dyadicPt N (floorDyadicIndex N u) ≤ u := by
  rcases Nat.eq_zero_or_pos (floorDyadicIndex N u) with hp0 | hp_pos
  · rw [hp0, dyadicPt_zero]; exact hu
  · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
    have hq_mem : q ∈ Finset.range (floorDyadicIndex N u) := by
      rw [hq, Finset.mem_range]; exact Nat.lt_succ_self q
    rw [← filter_dyadicPt_succ_le_eq_range, Finset.mem_filter] at hq_mem
    rw [hq]; exact hq_mem.2

private lemma floorDyadicPt_ge {N : ℕ} {u : ℝ} (_hu : 0 ≤ u) (huN : u ≤ N + 1) :
    u - (2 : ℝ)⁻¹ ^ N ≤ dyadicPt N (floorDyadicIndex N u) := by
  let K := (N + 1) * 2 ^ N
  let p := floorDyadicIndex N u
  have hp_le : p ≤ K := by
    simpa [p, floorDyadicIndex, K] using
      Finset.card_filter_le (Finset.range K) (fun i ↦ dyadicPt N (i + 1) ≤ u)
  rcases eq_or_lt_of_le hp_le with hpK | hplt
  · have hK : dyadicPt N K = N + 1 := by
      rw [dyadicPt_apply]; dsimp only [K]; push_cast
      rw [mul_div_cancel_right₀ _ (by positivity)]
    change u - (2 : ℝ)⁻¹ ^ N ≤ dyadicPt N p
    rw [hpK, hK]
    linarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N)]
  · have hnot_mem : p ∉ Finset.range (floorDyadicIndex N u) := by simp [p]
    rw [← filter_dyadicPt_succ_le_eq_range, Finset.mem_filter, Finset.mem_range] at hnot_mem
    have hgt : u < dyadicPt N (p + 1) := by
      by_contra! hle
      exact hnot_mem ⟨hplt, hle⟩
    have hstep : dyadicPt N (p + 1) = dyadicPt N p + (2 : ℝ)⁻¹ ^ N := by
      rw [dyadicPt_apply, dyadicPt_apply]; push_cast; rw [add_div, inv_pow, one_div]
    change u - (2 : ℝ)⁻¹ ^ N ≤ dyadicPt N p
    linarith

private lemma floorGridApprox_le (Ψ : ℝ → ℝ → ℝ) (hvan : VanishesAtHyperplanes Ψ)
    (hsup : IsSupermodular Ψ) (N : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    floorGridApprox Ψ N u v ≤ Ψ u v := by
  rw [floorGridApprox_eq Ψ hvan N u v]
  exact (hsup.mono_left hvan (dyadicPt_nonneg N _) (floorDyadicPt_le hu)
    (dyadicPt_nonneg N _)).trans
    (hsup.mono_right hvan hu (dyadicPt_nonneg N _) (floorDyadicPt_le hv))

private lemma tendsto_floorGridApprox {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun N : ℕ ↦ floorGridApprox Ψ N u v) atTop (𝓝 (Ψ u v)) := by
  have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hu_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (floorDyadicIndex N u)) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (Nat.ceil u)] with N hN
      have hceil : (⌈u⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hN.trans (Nat.le_add_right N 1)
      exact floorDyadicPt_ge hu ((Nat.le_ceil u).trans hceil)
    · exact .of_forall fun _ ↦ floorDyadicPt_le hu
  have hv_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (floorDyadicIndex N v)) atTop (𝓝 v) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (Nat.ceil v)] with N hN
      have hceil : (⌈v⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hN.trans (Nat.le_add_right N 1)
      exact floorDyadicPt_ge hv ((Nat.le_ceil v).trans hceil)
    · exact .of_forall fun _ ↦ floorDyadicPt_le hv
  have hpair : Tendsto
      (fun N : ℕ ↦ (dyadicPt N (floorDyadicIndex N u), dyadicPt N (floorDyadicIndex N v)))
      atTop (𝓝[(Ici 0 ×ˢ Ici 0)] (u, v)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hu_tend.prodMk_nhds hv_tend,
      .of_forall fun N ↦ ⟨dyadicPt_nonneg N _, dyadicPt_nonneg N _⟩⟩
  exact ((hcont (u, v) ⟨hu, hv⟩).tendsto.comp hpair).congr fun N ↦
    (floorGridApprox_eq Ψ hvan N u v).symm

end FloorGridDiscrepancy

section BallCenterUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
private lemma ofReal_floorGridApprox_mul_eq {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) (N : ℕ) (u v : E → ℝ) (x y : E) :
    ENNReal.ofReal (floorGridApprox Ψ N (u x) (v y) * j ‖x - y‖) =
      ∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ m ∈ Finset.range ((N + 1) * 2 ^ N),
        ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
          (({z : E | dyadicPt N (i + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) x *
            ({z : E | dyadicPt N (m + 1) ≤ v z}).indicator 1 y *
            ENNReal.ofReal (j ‖x - y‖)) := by
  let K := (N + 1) * 2 ^ N
  have hsum_eq :
      floorGridApprox Ψ N (u x) (v y) * j ‖x - y‖ =
        ∑ i ∈ Finset.range K, ∑ m ∈ Finset.range K,
          dyadicRectDiff Ψ N i m *
            ({t : ℝ | dyadicPt N (i + 1) ≤ t}).indicator (1 : ℝ → ℝ) (u x) *
            ({t : ℝ | dyadicPt N (m + 1) ≤ t}).indicator (1 : ℝ → ℝ) (v y) * j ‖x - y‖ := by
    dsimp only [floorGridApprox, K]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hsum_eq]
  trans ∑ i ∈ Finset.range K, ENNReal.ofReal (∑ m ∈ Finset.range K,
      dyadicRectDiff Ψ N i m *
        ({t : ℝ | dyadicPt N (i + 1) ≤ t}).indicator (1 : ℝ → ℝ) (u x) *
        ({t : ℝ | dyadicPt N (m + 1) ≤ t}).indicator (1 : ℝ → ℝ) (v y) * j ‖x - y‖)
  · exact ofReal_finset_sum_nn (Finset.range K) fun i _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (dyadicRectDiff_nonneg hsup N i m)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (hj.1 _ (norm_nonneg _))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ m ∈ Finset.range K, ENNReal.ofReal (dyadicRectDiff Ψ N i m *
        ({t : ℝ | dyadicPt N (i + 1) ≤ t}).indicator (1 : ℝ → ℝ) (u x) *
        ({t : ℝ | dyadicPt N (m + 1) ≤ t}).indicator (1 : ℝ → ℝ) (v y) * j ‖x - y‖)
    · exact ofReal_finset_sum_nn (Finset.range K) fun m _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (dyadicRectDiff_nonneg hsup N i m)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (hj.1 _ (norm_nonneg _))
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hi : dyadicPt N (i + 1) ≤ u x <;> by_cases hm : dyadicPt N (m + 1) ≤ v y <;>
        simp only [mem_ofPred_eq, hi, hm, not_false_eq_true, indicator_of_mem, indicator_of_notMem,
          Pi.one_apply, mul_one, one_mul, mul_zero, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_mul (dyadicRectDiff_nonneg hsup N i m)]

omit [Nontrivial E] in
private lemma rieszFunctional_floorGridApprox_eq {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) (hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖)
    (N : ℕ) {u v : E → ℝ} (hu_m : Measurable u) (hv_m : Measurable v) :
    rieszFunctional (floorGridApprox Ψ N) j u v =
      ∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ m ∈ Finset.range ((N + 1) * 2 ^ N),
        ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
          ∫⁻ x : E, ∫⁻ y : E,
            ({z : E | dyadicPt N (i + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) x *
            ({z : E | dyadicPt N (m + 1) ≤ v z}).indicator 1 y *
            ENNReal.ofReal (j ‖x - y‖) := by
  let K := (N + 1) * 2 ^ N
  have hbase_m : ∀ i m : ℕ, Measurable fun p : E × E ↦
      ({z : E | dyadicPt N (i + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) p.1 *
        ({z : E | dyadicPt N (m + 1) ≤ v z}).indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖) :=
    fun i m ↦
      (((measurable_const.indicator
          (measurableSet_le measurable_const hu_m)).comp measurable_fst).mul
        ((measurable_const.indicator
          (measurableSet_le measurable_const hv_m)).comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp hj_meas)
  have hterm_m : ∀ i m : ℕ, Measurable fun p : E × E ↦
      ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
        (({z : E | dyadicPt N (i + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) p.1 *
          ({z : E | dyadicPt N (m + 1) ≤ v z}).indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖)) :=
    fun i m ↦ measurable_const.mul (hbase_m i m)
  rw [rieszFunctional_def,
    lintegral_congr fun x ↦ lintegral_congr fun y ↦
      ofReal_floorGridApprox_mul_eq hsup hj N u v x y,
    lintegral_lintegral_finset_sum (Finset.range K) fun i _ ↦
      Finset.measurable_sum (Finset.range K) fun m _ ↦ hterm_m i m]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_lintegral_finset_sum (Finset.range K) fun m _ ↦ hterm_m i m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← lintegral_const_mul (ENNReal.ofReal (dyadicRectDiff Ψ N i m))
    (Measurable.lintegral_prod_right' (hbase_m i m))]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_const_mul (ENNReal.ofReal (dyadicRectDiff Ψ N i m))
    ((hbase_m i m).comp (measurable_const.prodMk measurable_id))

omit [Nontrivial E] in
private lemma ball_eq_of_ae_eq {r : ℝ} (hr : 0 < r) (u v : E)
    (huv : Metric.ball u r =ᵐ[volume] Metric.ball v r) : u = v := by
  by_contra huv_ne
  have hpos : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv_ne)
  let δ : ℝ := min (r / 2) (‖u - v‖ / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hpos)
  have hδ_le_r : δ ≤ r / 2 := min_le_left _ _
  have hδ_le_uv : δ ≤ ‖u - v‖ / 2 := min_le_right _ _
  let p : E := u + ((r - δ / 2) / ‖u - v‖) • (u - v)
  have hp_in : p ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
    linarith
  have hp_out : p ∉ Metric.closedBall v r := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le]
    have hpv : p - v = (1 + (r - δ / 2) / ‖u - v‖) • (u - v) := by
      dsimp only [p]; module
    rw [hpv, norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one
      (div_nonneg (by linarith) hpos.le)), add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  have hopen_pos : 0 < volume (Metric.ball u r \ Metric.closedBall v r) :=
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume ⟨p, hp_in, hp_out⟩
  have hnull : volume (Metric.ball u r \ Metric.closedBall v r) = 0 :=
    le_antisymm ((measure_mono (sdiff_subset_sdiff_right Metric.ball_subset_closedBall)).trans_eq
      (ae_eq_set.1 huv).1) zero_le
  exact hopen_pos.ne' hnull

end BallCenterUniqueness

section RieszSupermodularTheorem2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Equality characterization in the two-function supermodular Riesz inequality
(`[c4, Theorem 2]`)**: for jointly continuous strictly supermodular `Ψ` vanishing at
hyperplanes, strict Riesz kernel `j`, and `f, g ∈ F_n` (`VanishesAtInfinity`) not almost
everywhere zero with `J(f^*, g^*) < ∞`, equality `J(f, g) = J(f^*, g^*)` holds if and only if
`f(x) = f^*(x - x₀)` and `g(y) = g^*(y - x₀)` almost everywhere for a common `x₀ : E`. -/
theorem rieszFunctional_eq_schwarzRearrangement_iff {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) (hstrict_sup : IsStrictSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsStrictRieszKernel j) {f g : E → ℝ}
    (hf : VanishesAtInfinity f) (hf_ne : ¬ (f =ᵐ[volume] 0))
    (hg : VanishesAtInfinity g) (hg_ne : ¬ (g =ᵐ[volume] 0))
    (hfin_rhs : rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) < ⊤) :
    rieszFunctional Ψ j f g = rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) ↔
      ∃ x₀ : E,
        f =ᵐ[volume] (fun x : E ↦ schwarzSymm f (x - x₀)) ∧
        g =ᵐ[volume] (fun y : E ↦ schwarzSymm g (y - x₀)) := by
  constructor
  · intro heq
    have hsup : IsSupermodular Ψ := hstrict_sup.isSupermodular
    have hj_riesz : IsRieszKernel j := hj.isRieszKernel
    have hj_anti : Antitone fun t : ℝ ↦ j (max t 0) := fun a b hab ↦
      hj_riesz.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have hj_raw_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
      have hjeq : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
        funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
      rw [hjeq]
      exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm
    have hj_meas : Measurable fun p : E × E ↦ ENNReal.ofReal (j ‖p.1 - p.2‖) :=
      ENNReal.measurable_ofReal.comp hj_raw_meas
    let I_orig : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
      ∫⁻ x : E, ∫⁻ y : E,
        ({z : E | s < f z}).indicator (1 : E → ℝ≥0∞) x *
        ({z : E | t < g z}).indicator 1 y * ENNReal.ofReal (j ‖x - y‖)
    let I_star : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
      ∫⁻ x : E, ∫⁻ y : E,
        ({z : E | s < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) x *
        ({z : E | t < schwarzSymm g z}).indicator 1 y * ENNReal.ofReal (j ‖x - y‖)
    have h_I_le : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → I_orig s t ≤ I_star s t := by
      intro s t hs ht
      have hle0 : I_orig s t ≤
          ∫⁻ x : E, ∫⁻ y : E,
            (symmetrizedBall volume {z : E | s < f z}).indicator (1 : E → ℝ≥0∞) x *
            (symmetrizedBall volume {z : E | t < g z}).indicator 1 y *
            ENNReal.ofReal (j ‖x - y‖) :=
        lintegral_indicator_riesz_kernel_le
          (measurableSet_lt measurable_const hf.1) (measurableSet_lt measurable_const hg.1) hj_riesz
      refine hle0.trans_eq ?_
      have hA_ae := setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hf hs
      have hB_ae := setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hg ht
      refine lintegral_congr_ae ?_
      filter_upwards [hA_ae] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hB_ae] with y hy
      have hx_iff :
          x ∈ symmetrizedBall volume {z : E | s < f z} ↔ x ∈ {z : E | s < schwarzSymm f z} :=
        hx.symm
      have hy_iff :
          y ∈ symmetrizedBall volume {z : E | t < g z} ↔ y ∈ {z : E | t < schwarzSymm g z} :=
        hy.symm
      by_cases h1 : x ∈ {z : E | s < schwarzSymm f z} <;>
        by_cases h2 : y ∈ {z : E | t < schwarzSymm g z} <;>
        simp [hx_iff, hy_iff, h1, h2]
    have h_I_star_fin : ∀ {a b : ℝ}, 0 < a → 0 < b → I_star a b ≠ ⊤ := by
      intro a b ha hb htop
      have hΨ_pos : 0 < Ψ a b := by
        have h := hstrict_sup le_rfl ha le_rfl hb
        rw [hvan.1 a ha.le, hvan.2 b hb.le, hvan.1 0 le_rfl] at h
        linarith
      have hbase_m : Measurable fun p : E × E ↦
          ({z : E | a < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
            ({z : E | b < schwarzSymm g z}).indicator 1 p.2 *
            ENNReal.ofReal (j ‖p.1 - p.2‖) :=
        (((measurable_const.indicator
          (measurableSet_lt measurable_const (measurable_schwarzSymm f))).comp measurable_fst).mul
          ((measurable_const.indicator
            (measurableSet_lt measurable_const (measurable_schwarzSymm g))).comp
            measurable_snd)).mul hj_meas
      have h_le_J : ENNReal.ofReal (Ψ a b) * I_star a b ≤
          rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) := by
        rw [rieszFunctional_def, ← lintegral_const_mul (ENNReal.ofReal (Ψ a b))
          (Measurable.lintegral_prod_right' hbase_m)]
        refine lintegral_mono fun x ↦ ?_
        rw [← lintegral_const_mul' (ENNReal.ofReal (Ψ a b)) _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        by_cases hx : a < schwarzSymm f x <;> by_cases hy : b < schwarzSymm g y
        · simp only [mem_ofPred_eq, hx, hy, indicator_of_mem, Pi.one_apply, mul_one, one_mul,
            ← ENNReal.ofReal_mul hΨ_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hΨ_mono : Ψ a b ≤ Ψ (schwarzSymm f x) (schwarzSymm g y) :=
            (hsup.mono_left hvan ha.le hx.le hb.le).trans
              (hsup.mono_right hvan (ha.trans hx).le hb.le hy.le)
          exact mul_le_mul_of_nonneg_right hΨ_mono (hj.1 _ (norm_nonneg _))
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hΨ_pos).ne'] at h_le_J
      exact not_top_lt (h_le_J.trans_lt hfin_rhs)
    -- Step 1: `I_orig a b = I_star a b` for all `a > 0`, `b > 0`
    have h_I_eq : ∀ {a b : ℝ}, 0 < a → 0 < b → I_orig a b = I_star a b := by
      intro a b ha hb
      refine le_antisymm (h_I_le ha.le hb.le) ?_
      by_contra! hlt
      -- Right-continuity of `I_star` gives `ε > 0` with `I_orig a b < I_star (a + ε) (b + ε)`
      have h_sup_I : (⨆ m : ℕ, I_star (a + (2 : ℝ)⁻¹ ^ m) (b + (2 : ℝ)⁻¹ ^ m)) = I_star a b := by
        have h_prod_I : ∀ s t : ℝ, I_star s t =
            ∫⁻ p : E × E,
              ({z : E | s < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
              ({z : E | t < schwarzSymm g z}).indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖) :=
          fun s t ↦ (lintegral_prod _
            ((((measurable_const.indicator
              (measurableSet_lt measurable_const (measurable_schwarzSymm f))).comp
              measurable_fst).mul
              ((measurable_const.indicator
                (measurableSet_lt measurable_const (measurable_schwarzSymm g))).comp
                measurable_snd)).mul
              hj_meas).aemeasurable).symm
        simp_rw [h_prod_I]
        have hseq_mono : Monotone fun m : ℕ ↦ fun p : E × E ↦
            ({z : E | a + (2 : ℝ)⁻¹ ^ m < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
            ({z : E | b + (2 : ℝ)⁻¹ ^ m < schwarzSymm g z}).indicator 1 p.2 *
            ENNReal.ofReal (j ‖p.1 - p.2‖) := by
          intro m n hmn p
          have hpow_anti : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
          refine mul_le_mul_of_nonneg_right (mul_le_mul'
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ by
              simp only [mem_ofPred_eq] at hz ⊢; linarith) (fun _ ↦ zero_le) p.1)
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ by
              simp only [mem_ofPred_eq] at hz ⊢; linarith) (fun _ ↦ zero_le) p.2))
            zero_le
        rw [← lintegral_iSup
          (f := fun m : ℕ ↦ fun p : E × E ↦
            ({z : E | a + (2 : ℝ)⁻¹ ^ m < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
            ({z : E | b + (2 : ℝ)⁻¹ ^ m < schwarzSymm g z}).indicator 1 p.2 *
            ENNReal.ofReal (j ‖p.1 - p.2‖))
          (fun m ↦
            ((((measurable_const.indicator
              (measurableSet_lt measurable_const (measurable_schwarzSymm f))).comp
              measurable_fst).mul
              ((measurable_const.indicator
                (measurableSet_lt measurable_const (measurable_schwarzSymm g))).comp
                measurable_snd)).mul
              hj_meas : Measurable fun p : E × E ↦
              ({z : E | a + (2 : ℝ)⁻¹ ^ m < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
              ({z : E | b + (2 : ℝ)⁻¹ ^ m < schwarzSymm g z}).indicator 1 p.2 *
              ENNReal.ofReal (j ‖p.1 - p.2‖)))
          hseq_mono]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : a < schwarzSymm f p.1 ∧ b < schwarzSymm g p.2
        · have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
          obtain ⟨m₁, hm₁⟩ := (hpow.eventually (gt_mem_nhds (sub_pos.mpr hp.1))).exists
          obtain ⟨m₂, hm₂⟩ := (hpow.eventually (gt_mem_nhds (sub_pos.mpr hp.2))).exists
          let m := max m₁ m₂
          have hm1' : a + (2 : ℝ)⁻¹ ^ m < schwarzSymm f p.1 := by
            have hle : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ m₁ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
            linarith
          have hm2' : b + (2 : ℝ)⁻¹ ^ m < schwarzSymm g p.2 := by
            have hle : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ m₂ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
            linarith
          refine le_antisymm (iSup_le fun k ↦ mul_le_mul_of_nonneg_right (mul_le_mul'
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ by
              simp only [mem_ofPred_eq] at hz ⊢
              linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]) (fun _ ↦ zero_le) p.1)
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ by
              simp only [mem_ofPred_eq] at hz ⊢
              linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]) (fun _ ↦ zero_le) p.2))
            zero_le) ?_
          have hval : ({z : E | a + (2 : ℝ)⁻¹ ^ m < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
              ({z : E | b + (2 : ℝ)⁻¹ ^ m < schwarzSymm g z}).indicator 1 p.2 *
              ENNReal.ofReal (j ‖p.1 - p.2‖) =
              ({z : E | a < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
              ({z : E | b < schwarzSymm g z}).indicator 1 p.2 *
              ENNReal.ofReal (j ‖p.1 - p.2‖) := by
            simp only [mem_ofPred_eq, hp.1, hp.2, hm1', hm2', indicator_of_mem, Pi.one_apply,
              mul_one, one_mul]
          rw [← hval]
          exact le_iSup (fun k ↦
            ({z : E | a + (2 : ℝ)⁻¹ ^ k < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
            ({z : E | b + (2 : ℝ)⁻¹ ^ k < schwarzSymm g z}).indicator 1 p.2 *
            ENNReal.ofReal (j ‖p.1 - p.2‖)) m
        · rw [not_and_or] at hp
          rcases hp with hp1 | hp2
          · simp only [mem_ofPred_eq, hp1, not_false_eq_true, indicator_of_notMem, zero_mul]
            refine iSup_eq_bot.mpr fun m ↦ ?_
            have hnot : ¬ a + (2 : ℝ)⁻¹ ^ m < schwarzSymm f p.1 := by
              linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)]
            simp only [mem_ofPred_eq, hnot, not_false_eq_true, indicator_of_notMem, zero_mul]
            rfl
          · simp only [mem_ofPred_eq, hp2, not_false_eq_true, indicator_of_notMem, mul_zero,
              zero_mul]
            refine iSup_eq_bot.mpr fun m ↦ ?_
            have hnot : ¬ b + (2 : ℝ)⁻¹ ^ m < schwarzSymm g p.2 := by
              linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)]
            simp only [mem_ofPred_eq, hnot, not_false_eq_true, indicator_of_notMem, mul_zero,
              zero_mul]
            rfl
      rw [← h_sup_I, lt_iSup_iff] at hlt
      obtain ⟨m, hm⟩ := hlt
      let ε : ℝ := (2 : ℝ)⁻¹ ^ m
      have hε : 0 < ε := by positivity
      have hI_fin : I_star (a + ε) (b + ε) ≠ ⊤ := h_I_star_fin (by linarith) (by linarith)
      let η : ℝ := (I_star (a + ε) (b + ε) - I_orig a b).toReal / 2
      have hη_pos : 0 < η := by
        have hdiff_pos : 0 < I_star (a + ε) (b + ε) - I_orig a b := tsub_pos_of_lt hm
        have hdiff_ne : I_star (a + ε) (b + ε) - I_orig a b ≠ ⊤ :=
          (tsub_le_self.trans_lt (lt_top_iff_ne_top.mpr hI_fin)).ne
        exact half_pos (ENNReal.toReal_pos hdiff_pos.ne' hdiff_ne)
      have h_gap_on_box : ∀ {s t : ℝ}, a ≤ s → s ≤ a + ε → b ≤ t → t ≤ b + ε →
          I_orig s t + ENNReal.ofReal η ≤ I_star s t := by
        intro s t has hsa hbt htb
        have h1 : I_orig s t ≤ I_orig a b :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul'
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ has.trans_lt hz) (fun _ ↦ zero_le) x)
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ hbt.trans_lt hz) (fun _ ↦ zero_le) y))
            zero_le
        have h2 : I_star (a + ε) (b + ε) ≤ I_star s t :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul'
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ hsa.trans_lt hz) (fun _ ↦ zero_le) x)
            (Set.indicator_le_indicator_of_subset (fun z hz ↦ htb.trans_lt hz) (fun _ ↦ zero_le) y))
            zero_le
        have h3 : I_orig a b + ENNReal.ofReal η ≤ I_star (a + ε) (b + ε) := by
          have hsub_eq : ENNReal.ofReal ((I_star (a + ε) (b + ε) - I_orig a b).toReal) =
              I_star (a + ε) (b + ε) - I_orig a b :=
            ENNReal.ofReal_toReal (tsub_le_self.trans_lt (lt_top_iff_ne_top.mpr hI_fin)).ne
          have hhalf : ENNReal.ofReal η ≤ I_star (a + ε) (b + ε) - I_orig a b := by
            rw [← hsub_eq]
            exact ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
          calc I_orig a b + ENNReal.ofReal η
              ≤ I_orig a b + (I_star (a + ε) (b + ε) - I_orig a b) := add_le_add_right hhalf _
            _ = I_star (a + ε) (b + ε) := add_tsub_cancel_of_le hm.le
        exact (add_le_add_left h1 _).trans (h3.trans h2)
      -- Use `floorGridApprox` to get a uniform gap `c₀ / 2 * η` between `J(f, g)` and `J(f*, g*)`
      let c₀ : ℝ := Ψ (a + ε) (b + ε) - Ψ (a + ε) b - Ψ a (b + ε) + Ψ a b
      have hc₀ : 0 < c₀ := hstrict_sup ha.le (by linarith) hb.le (by linarith)
      let i₁ : ℕ → ℕ := fun N ↦ Nat.ceil (a * (2 : ℝ) ^ N)
      let i₂ : ℕ → ℕ := fun N ↦ Nat.floor ((a + ε) * (2 : ℝ) ^ N)
      let j₁ : ℕ → ℕ := fun N ↦ Nat.ceil (b * (2 : ℝ) ^ N)
      let j₂ : ℕ → ℕ := fun N ↦ Nat.floor ((b + ε) * (2 : ℝ) ^ N)
      have h_i1_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (i₁ N)) atTop (𝓝 a) := by
        have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [add_zero] using tendsto_const_nhds.add hpow) (.of_forall fun N ↦ ?_)
          (.of_forall fun N ↦ ?_)
        · rw [dyadicPt_apply]; dsimp only [i₁]
          rw [le_div_iff₀ (by positivity)]
          exact Nat.le_ceil _
        · rw [dyadicPt_apply]; dsimp only [i₁]
          have h1 : (Nat.ceil (a * (2 : ℝ) ^ N) : ℝ) ≤ a * (2 : ℝ) ^ N + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          calc (Nat.ceil (a * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N
              ≤ (a * (2 : ℝ) ^ N + 1) / (2 : ℝ) ^ N := div_le_div_of_nonneg_right h1 (by positivity)
            _ = a + (2 : ℝ)⁻¹ ^ N := by
                rw [add_div, mul_div_cancel_right₀ _ (by positivity), one_div, inv_pow]
      have h_i2_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (i₂ N)) atTop (𝓝 (a + ε)) := by
        have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow) tendsto_const_nhds
          (.of_forall fun N ↦ ?_) (.of_forall fun N ↦ ?_)
        · rw [dyadicPt_apply]; dsimp only [i₂]
          have h1 : (a + ε) * (2 : ℝ) ^ N - 1 ≤ (Nat.floor ((a + ε) * (2 : ℝ) ^ N) : ℝ) :=
            (Nat.sub_one_lt_floor _).le
          calc a + ε - (2 : ℝ)⁻¹ ^ N
              = ((a + ε) * (2 : ℝ) ^ N - 1) / (2 : ℝ) ^ N := by
                rw [sub_div, mul_div_cancel_right₀ _ (by positivity), one_div, inv_pow]
            _ ≤ (Nat.floor ((a + ε) * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N :=
                div_le_div_of_nonneg_right h1 (by positivity)
        · rw [dyadicPt_apply]; dsimp only [i₂]
          rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (by positivity)
      have h_j1_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (j₁ N)) atTop (𝓝 b) := by
        have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [add_zero] using tendsto_const_nhds.add hpow) (.of_forall fun N ↦ ?_)
          (.of_forall fun N ↦ ?_)
        · rw [dyadicPt_apply]; dsimp only [j₁]
          rw [le_div_iff₀ (by positivity)]
          exact Nat.le_ceil _
        · rw [dyadicPt_apply]; dsimp only [j₁]
          have h1 : (Nat.ceil (b * (2 : ℝ) ^ N) : ℝ) ≤ b * (2 : ℝ) ^ N + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          calc (Nat.ceil (b * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N
              ≤ (b * (2 : ℝ) ^ N + 1) / (2 : ℝ) ^ N := div_le_div_of_nonneg_right h1 (by positivity)
            _ = b + (2 : ℝ)⁻¹ ^ N := by
                rw [add_div, mul_div_cancel_right₀ _ (by positivity), one_div, inv_pow]
      have h_j2_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (j₂ N)) atTop (𝓝 (b + ε)) := by
        have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow) tendsto_const_nhds
          (.of_forall fun N ↦ ?_) (.of_forall fun N ↦ ?_)
        · rw [dyadicPt_apply]; dsimp only [j₂]
          have h1 : (b + ε) * (2 : ℝ) ^ N - 1 ≤ (Nat.floor ((b + ε) * (2 : ℝ) ^ N) : ℝ) :=
            (Nat.sub_one_lt_floor _).le
          calc b + ε - (2 : ℝ)⁻¹ ^ N
              = ((b + ε) * (2 : ℝ) ^ N - 1) / (2 : ℝ) ^ N := by
                rw [sub_div, mul_div_cancel_right₀ _ (by positivity), one_div, inv_pow]
            _ ≤ (Nat.floor ((b + ε) * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N :=
                div_le_div_of_nonneg_right h1 (by positivity)
        · rw [dyadicPt_apply]; dsimp only [j₂]
          rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (by positivity)
      have h_box_diff_tend : Tendsto
          (fun N : ℕ ↦
            Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₂ N)) -
            Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₁ N)) -
            Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₂ N)) +
            Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₁ N)))
          atTop (𝓝 c₀) := by
        have hp22 : Tendsto (fun N ↦ (dyadicPt N (i₂ N), dyadicPt N (j₂ N)))
            atTop (𝓝[(Ici 0 ×ˢ Ici 0)] (a + ε, b + ε)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨h_i2_tend.prodMk_nhds h_j2_tend,
            .of_forall fun N ↦ ⟨dyadicPt_nonneg N _, dyadicPt_nonneg N _⟩⟩
        have hp21 : Tendsto (fun N ↦ (dyadicPt N (i₂ N), dyadicPt N (j₁ N)))
            atTop (𝓝[(Ici 0 ×ˢ Ici 0)] (a + ε, b)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨h_i2_tend.prodMk_nhds h_j1_tend,
            .of_forall fun N ↦ ⟨dyadicPt_nonneg N _, dyadicPt_nonneg N _⟩⟩
        have hp12 : Tendsto (fun N ↦ (dyadicPt N (i₁ N), dyadicPt N (j₂ N)))
            atTop (𝓝[(Ici 0 ×ˢ Ici 0)] (a, b + ε)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨h_i1_tend.prodMk_nhds h_j2_tend,
            .of_forall fun N ↦ ⟨dyadicPt_nonneg N _, dyadicPt_nonneg N _⟩⟩
        have hp11 : Tendsto (fun N ↦ (dyadicPt N (i₁ N), dyadicPt N (j₁ N)))
            atTop (𝓝[(Ici 0 ×ˢ Ici 0)] (a, b)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨h_i1_tend.prodMk_nhds h_j1_tend,
            .of_forall fun N ↦ ⟨dyadicPt_nonneg N _, dyadicPt_nonneg N _⟩⟩
        exact ((((hcont (a + ε, b + ε)
          ⟨add_nonneg ha.le hε.le, add_nonneg hb.le hε.le⟩).tendsto.comp hp22).sub
          ((hcont (a + ε, b) ⟨add_nonneg ha.le hε.le, hb.le⟩).tendsto.comp hp21)).sub
          ((hcont (a, b + ε) ⟨ha.le, add_nonneg hb.le hε.le⟩).tendsto.comp hp12)).add
          ((hcont (a, b) ⟨ha.le, hb.le⟩).tendsto.comp hp11)
      have h_ev_large : ∀ᶠ N : ℕ in atTop,
          i₁ N ≤ i₂ N ∧ j₁ N ≤ j₂ N ∧
          i₂ N ≤ (N + 1) * 2 ^ N ∧ j₂ N ≤ (N + 1) * 2 ^ N ∧
          c₀ / 2 ≤
            Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₂ N)) -
            Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₁ N)) -
            Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₂ N)) +
            Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₁ N)) := by
        have h1 : ∀ᶠ N : ℕ in atTop, dyadicPt N (i₁ N) < dyadicPt N (i₂ N) :=
          ((h_i2_tend.sub h_i1_tend).eventually
            (lt_mem_nhds (sub_pos.mpr (lt_add_of_pos_right a hε)))).mono fun _ h ↦ sub_pos.mp h
        have h2 : ∀ᶠ N : ℕ in atTop, dyadicPt N (j₁ N) < dyadicPt N (j₂ N) :=
          ((h_j2_tend.sub h_j1_tend).eventually
            (lt_mem_nhds (sub_pos.mpr (lt_add_of_pos_right b hε)))).mono fun _ h ↦ sub_pos.mp h
        have h3 : ∀ᶠ N : ℕ in atTop, c₀ / 2 <
            Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₂ N)) -
            Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₁ N)) -
            Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₂ N)) +
            Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₁ N)) :=
          h_box_diff_tend.eventually (lt_mem_nhds (half_lt_self hc₀))
        filter_upwards [h1, h2, h3, eventually_ge_atTop (Nat.ceil (a + ε + b + ε))] with
          N hi hj' hc hN
        have hi_le : i₁ N ≤ i₂ N := by
          by_contra! hgt
          exact not_lt.mpr (dyadicPt_strictMono N hgt).le hi
        have hj_le : j₁ N ≤ j₂ N := by
          by_contra! hgt
          exact not_lt.mpr (dyadicPt_strictMono N hgt).le hj'
        have hi2_bound : i₂ N ≤ (N + 1) * 2 ^ N := by
          rw [← Nat.cast_le (α := ℝ)]
          dsimp only [i₂]
          push_cast
          have hleN : a + ε ≤ N + 1 :=
            (by linarith : a + ε ≤ a + ε + b + ε).trans
              ((Nat.le_ceil _).trans (by exact_mod_cast hN.trans (Nat.le_add_right N 1)))
          exact (Nat.floor_le (by positivity)).trans
            (mul_le_mul_of_nonneg_right hleN (by positivity))
        have hj2_bound : j₂ N ≤ (N + 1) * 2 ^ N := by
          rw [← Nat.cast_le (α := ℝ)]
          dsimp only [j₂]
          push_cast
          have hleN : b + ε ≤ N + 1 :=
            (by linarith : b + ε ≤ a + ε + b + ε).trans
              ((Nat.le_ceil _).trans (by exact_mod_cast hN.trans (Nat.le_add_right N 1)))
          exact (Nat.floor_le (by positivity)).trans
            (mul_le_mul_of_nonneg_right hleN (by positivity))
        exact ⟨hi_le, hj_le, hi2_bound, hj2_bound, hc.le⟩
      have h_grid_gap : ∀ᶠ N : ℕ in atTop,
          rieszFunctional (floorGridApprox Ψ N) j f g + ENNReal.ofReal ((c₀ / 2) * η) ≤
            rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) := by
        filter_upwards [h_ev_large] with N ⟨hi_le, hj_le, hi2_bound, hj2_bound, hc_half⟩
        let K := (N + 1) * 2 ^ N
        -- Compare term-by-term and gain `ENNReal.ofReal (dyadicRectDiff Ψ N i m * η)`
        have h_term_le : ∀ i m : ℕ,
            ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
              (∫⁻ x : E, ∫⁻ y : E,
                ({z : E | dyadicPt N (i + 1) ≤ f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | dyadicPt N (m + 1) ≤ g z}).indicator 1 y *
                ENNReal.ofReal (j ‖x - y‖)) ≤
            ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
              (∫⁻ x : E, ∫⁻ y : E,
                ({z : E | dyadicPt N (i + 1) ≤ schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | dyadicPt N (m + 1) ≤ schwarzSymm g z}).indicator 1 y *
                ENNReal.ofReal (j ‖x - y‖)) := fun i m ↦ by
          refine mul_le_mul_right ?_ _
          have h_le_set : ∀ (c d : ℝ), 0 < c → 0 < d →
              (∫⁻ x : E, ∫⁻ y : E,
                ({z : E | c ≤ f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | d ≤ g z}).indicator 1 y * ENNReal.ofReal (j ‖x - y‖)) ≤
              ∫⁻ x : E, ∫⁻ y : E,
                ({z : E | c ≤ schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | d ≤ schwarzSymm g z}).indicator 1 y * ENNReal.ofReal (j ‖x - y‖) := by
            intro c d hc hd
            have h_inter : ∀ (u : E → ℝ) (t : ℝ), 0 < t →
                (∀ z, 0 ≤ u z) →
                ∀ z : E, ({w : E | t ≤ u w}).indicator (1 : E → ℝ≥0∞) z =
                  ⨅ k : ℕ, ({w : E | max (t - (2 : ℝ)⁻¹ ^ k) 0 < u w}).indicator 1 z := by
              intro u t ht hu_nn z
              by_cases hz : t ≤ u z
              · simp only [mem_ofPred_eq, hz, indicator_of_mem, Pi.one_apply]
                symm
                refine iInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun k ↦ by
                  have hlt' : max (t - (2 : ℝ)⁻¹ ^ k) 0 < u z :=
                    max_lt (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)])
                      (ht.trans_le hz)
                  rw [Set.indicator_of_mem hlt']; exact le_rfl) (fun w hw ↦ ⟨0, by
                    have hlt' : max (t - (2 : ℝ)⁻¹ ^ 0) 0 < u z :=
                      max_lt (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 0)])
                        (ht.trans_le hz)
                    rwa [Set.indicator_of_mem hlt']⟩)
              · simp only [mem_ofPred_eq, hz, not_false_eq_true, indicator_of_notMem]
                symm
                refine le_antisymm ?_ bot_le
                have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
                  tendsto_pow_atTop_nhds_zero_of_lt_one
                    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
                obtain ⟨k, hk⟩ :=
                  (hpow.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hz)))).exists
                have hnot : ¬ max (t - (2 : ℝ)⁻¹ ^ k) 0 < u z := by
                  rw [not_lt]; exact (le_max_left _ _).trans' (by linarith)
                calc (⨅ m : ℕ,
                        ({w : E | max (t - (2 : ℝ)⁻¹ ^ m) 0 < u w}).indicator (1 : E → ℝ≥0∞) z)
                    ≤ ({w : E | max (t - (2 : ℝ)⁻¹ ^ k) 0 < u w}).indicator 1 z := iInf_le _ k
                  _ = 0 := Set.indicator_of_notMem hnot _
            have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one
                (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
            obtain ⟨k₀, hk₀⟩ :=
              (hpow.eventually (gt_mem_nhds (lt_min (half_pos hc) (half_pos hd)))).exists
            have hk₀_c : (2 : ℝ)⁻¹ ^ k₀ < c / 2 := lt_of_lt_of_le hk₀ (min_le_left _ _)
            have hk₀_d : (2 : ℝ)⁻¹ ^ k₀ < d / 2 := lt_of_lt_of_le hk₀ (min_le_right _ _)
            let ak : ℕ → ℝ := fun k ↦ max (c - (2 : ℝ)⁻¹ ^ (k + k₀)) 0
            let bk : ℕ → ℝ := fun k ↦ max (d - (2 : ℝ)⁻¹ ^ (k + k₀)) 0
            have hak_ge : ∀ k : ℕ, c / 2 ≤ ak k := fun k ↦ by
              have hp : (2 : ℝ)⁻¹ ^ (k + k₀) ≤ (2 : ℝ)⁻¹ ^ k₀ :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k₀ k)
              exact (le_max_left _ _).trans' (by linarith)
            have hbk_ge : ∀ k : ℕ, d / 2 ≤ bk k := fun k ↦ by
              have hp : (2 : ℝ)⁻¹ ^ (k + k₀) ≤ (2 : ℝ)⁻¹ ^ k₀ :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k₀ k)
              exact (le_max_left _ _).trans' (by linarith)
            have hak_mono : Monotone ak := fun m n hmn ↦ max_le_max
              (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (Nat.add_le_add_right hmn k₀)) c) le_rfl
            have hbk_mono : Monotone bk := fun m n hmn ↦ max_le_max
              (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (Nat.add_le_add_right hmn k₀)) d) le_rfl
            let Φk : ℕ → E × E → ℝ≥0∞ := fun k p ↦
              ({z : E | ak k < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
              ({z : E | bk k < schwarzSymm g z}).indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖)
            have hΦk_meas : ∀ k : ℕ, Measurable (Φk k) := fun k ↦
              (((measurable_const.indicator
                (measurableSet_lt measurable_const (measurable_schwarzSymm f))).comp
                measurable_fst).mul
                ((measurable_const.indicator
                  (measurableSet_lt measurable_const (measurable_schwarzSymm g))).comp
                  measurable_snd)).mul hj_meas
            have hΦk_anti : Antitone Φk := fun m n hmn p ↦
              mul_le_mul_of_nonneg_right (mul_le_mul'
                (Set.indicator_le_indicator_of_subset
                  (fun z hz ↦ (hak_mono hmn).trans_lt hz) (fun _ ↦ zero_le) p.1)
                (Set.indicator_le_indicator_of_subset
                  (fun z hz ↦ (hbk_mono hmn).trans_lt hz) (fun _ ↦ zero_le) p.2)) (by positivity)
            have hΦk_fin : (∫⁻ p : E × E, Φk 0 p) ≠ ⊤ := by
              have heq0 : (∫⁻ p : E × E, Φk 0 p) = I_star (ak 0) (bk 0) :=
                lintegral_prod _ (hΦk_meas 0).aemeasurable
              have hle0 : I_star (ak 0) (bk 0) ≤ I_star (c / 2) (d / 2) :=
                lintegral_mono fun x ↦ lintegral_mono fun y ↦
                  mul_le_mul_of_nonneg_right (mul_le_mul'
                    (Set.indicator_le_indicator_of_subset
                      (fun z hz ↦ (hak_ge 0).trans_lt hz) (fun _ ↦ zero_le) x)
                    (Set.indicator_le_indicator_of_subset
                      (fun z hz ↦ (hbk_ge 0).trans_lt hz) (fun _ ↦ zero_le) y)) (by positivity)
              rw [heq0]
              exact (hle0.trans_lt (lt_top_iff_ne_top.mpr
                (h_I_star_fin (half_pos hc) (half_pos hd)))).ne
            have h_lim_Φ : ∀ p : E × E, (⨅ k : ℕ, Φk k p) =
                ({z : E | c ≤ schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1 *
                ({z : E | d ≤ schwarzSymm g z}).indicator 1 p.2 *
                ENNReal.ofReal (j ‖p.1 - p.2‖) := by
              intro p
              have h1 :
                  (⨅ k : ℕ, ({z : E | ak k < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1) =
                  ({z : E | c ≤ schwarzSymm f z}).indicator 1 p.1 := by
                rw [h_inter (schwarzSymm f) c hc (schwarzSymm_nonneg f)]
                refine le_antisymm (le_iInf fun m ↦ ?_) (le_iInf fun k ↦ iInf_le _ (k + k₀))
                exact (iInf_le _ m).trans (Set.indicator_le_indicator_of_subset (fun z hz ↦
                  (max_le_max (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                    (Nat.le_add_right m k₀)) c) le_rfl).trans_lt hz) (fun _ ↦ zero_le) p.1)
              have h2 :
                  (⨅ k : ℕ, ({z : E | bk k < schwarzSymm g z}).indicator (1 : E → ℝ≥0∞) p.2) =
                  ({z : E | d ≤ schwarzSymm g z}).indicator 1 p.2 := by
                rw [h_inter (schwarzSymm g) d hd (schwarzSymm_nonneg g)]
                refine le_antisymm (le_iInf fun m ↦ ?_) (le_iInf fun k ↦ iInf_le _ (k + k₀))
                exact (iInf_le _ m).trans (Set.indicator_le_indicator_of_subset (fun z hz ↦
                  (max_le_max (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                    (Nat.le_add_right m k₀)) d) le_rfl).trans_lt hz) (fun _ ↦ zero_le) p.2)
              have h_ind_zero : ∀ (u : E → ℝ) (tk : ℕ → ℝ) (z : E),
                  (⨅ k : ℕ, ({w : E | tk k < u w}).indicator (1 : E → ℝ≥0∞) z) = 0 →
                  ∃ k : ℕ, ¬ tk k < u z := by
                intro u tk z hinf
                by_contra! hall
                have h1' :
                    (⨅ k : ℕ, ({w : E | tk k < u w}).indicator (1 : E → ℝ≥0∞) z) = 1 := by
                  rw [iInf_congr fun k ↦ Set.indicator_of_mem (hall k) _]
                  exact ciInf_const
                rw [h1'] at hinf; exact one_ne_zero hinf
              by_cases hcf : c ≤ schwarzSymm f p.1
              · by_cases hdg : d ≤ schwarzSymm g p.2
                · have hc_all : ∀ k : ℕ, ak k < schwarzSymm f p.1 := fun k ↦ by
                    have h1' := h1
                    simp only [mem_ofPred_eq, hcf, indicator_of_mem, Pi.one_apply] at h1'
                    by_contra! hle
                    have h0 :
                        (⨅ m : ℕ,
                          ({z : E | ak m < schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) p.1) = 0 :=
                      le_antisymm
                        ((iInf_le _ k).trans (Set.indicator_of_notMem (not_lt.mpr hle) _).le) bot_le
                    rw [h0] at h1'; exact zero_ne_one h1'
                  have hd_all : ∀ k : ℕ, bk k < schwarzSymm g p.2 := fun k ↦ by
                    have h2' := h2
                    simp only [mem_ofPred_eq, hdg, indicator_of_mem, Pi.one_apply] at h2'
                    by_contra! hle
                    have h0 :
                        (⨅ m : ℕ,
                          ({z : E | bk m < schwarzSymm g z}).indicator (1 : E → ℝ≥0∞) p.2) = 0 :=
                      le_antisymm
                        ((iInf_le _ k).trans (Set.indicator_of_notMem (not_lt.mpr hle) _).le) bot_le
                    rw [h0] at h2'; exact zero_ne_one h2'
                  simp only [Φk, mem_ofPred_eq, hcf, hdg, hc_all, hd_all, indicator_of_mem,
                    Pi.one_apply, mul_one, one_mul]
                  exact ciInf_const
                · simp only [mem_ofPred_eq, hdg, not_false_eq_true, indicator_of_notMem,
                    mul_zero, zero_mul] at h2 ⊢
                  obtain ⟨k, hk⟩ := h_ind_zero (schwarzSymm g) bk p.2 h2
                  refine le_antisymm ((iInf_le _ k).trans ?_) bot_le
                  simp only [Φk, mem_ofPred_eq, hk, not_false_eq_true, indicator_of_notMem,
                    mul_zero, zero_mul, le_refl]
              · simp only [mem_ofPred_eq, hcf, not_false_eq_true, indicator_of_notMem,
                  zero_mul] at h1 ⊢
                obtain ⟨k, hk⟩ := h_ind_zero (schwarzSymm f) ak p.1 h1
                refine le_antisymm ((iInf_le _ k).trans ?_) bot_le
                simp only [Φk, mem_ofPred_eq, hk, not_false_eq_true, indicator_of_notMem,
                  zero_mul, le_refl]
            have h_prod_rhs :
                (∫⁻ x : E, ∫⁻ y : E,
                  ({z : E | c ≤ schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) x *
                  ({z : E | d ≤ schwarzSymm g z}).indicator 1 y * ENNReal.ofReal (j ‖x - y‖)) =
                ∫⁻ p : E × E, ⨅ k : ℕ, Φk k p := by
              simp_rw [h_lim_Φ]
              exact (lintegral_prod _
                ((((measurable_const.indicator
                  (measurableSet_le measurable_const (measurable_schwarzSymm f))).comp
                  measurable_fst).mul
                  ((measurable_const.indicator
                    (measurableSet_le measurable_const (measurable_schwarzSymm g))).comp
                    measurable_snd)).mul hj_meas).aemeasurable).symm
            have h_k_le : ∀ k : ℕ,
                (∫⁻ x : E, ∫⁻ y : E,
                  ({z : E | c ≤ f z}).indicator (1 : E → ℝ≥0∞) x *
                  ({z : E | d ≤ g z}).indicator 1 y * ENNReal.ofReal (j ‖x - y‖)) ≤
                I_star (ak k) (bk k) := by
              intro k
              have hak_lt : ak k < c :=
                max_lt (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + k₀))]) hc
              have hbk_lt : bk k < d :=
                max_lt (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + k₀))]) hd
              refine (lintegral_mono fun x ↦ lintegral_mono fun y ↦
                mul_le_mul_of_nonneg_right (mul_le_mul'
                  (Set.indicator_le_indicator_of_subset
                    (fun z hz ↦ hak_lt.trans_le hz) (fun _ ↦ zero_le) x)
                  (Set.indicator_le_indicator_of_subset
                    (fun z hz ↦ hbk_lt.trans_le hz) (fun _ ↦ zero_le) y))
                  zero_le).trans
                (h_I_le (le_max_right _ _) (le_max_right _ _))
            rw [h_prod_rhs, lintegral_iInf' (fun k ↦ (hΦk_meas k).aemeasurable)
              (Filter.Eventually.of_forall fun p k₁ k₂ hk ↦ hΦk_anti hk p) hΦk_fin]
            refine le_iInf fun k ↦ ?_
            have heqk : (∫⁻ p : E × E, Φk k p) = I_star (ak k) (bk k) :=
              lintegral_prod _ (hΦk_meas k).aemeasurable
            rw [heqk]
            exact h_k_le k
          exact h_le_set (dyadicPt N (i + 1)) (dyadicPt N (m + 1))
            ((dyadicPt_zero N) ▸ dyadicPt_strictMono N (Nat.succ_pos i))
            ((dyadicPt_zero N) ▸ dyadicPt_strictMono N (Nat.succ_pos m))
        let S_all : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K
        let S_box : Finset (ℕ × ℕ) := Finset.Ico (i₁ N) (i₂ N) ×ˢ Finset.Ico (j₁ N) (j₂ N)
        have hS_sub : S_box ⊆ S_all := by
          intro ⟨i, m⟩ hmem
          simp only [S_box, S_all, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hmem ⊢
          exact ⟨hmem.1.2.trans_le hi2_bound, hmem.2.2.trans_le hj2_bound⟩
        have h_box_gain : ∀ p ∈ S_box,
            ENNReal.ofReal (dyadicRectDiff Ψ N p.1 p.2) *
              (∫⁻ x : E, ∫⁻ y : E,
                ({z : E | dyadicPt N (p.1 + 1) ≤ f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | dyadicPt N (p.2 + 1) ≤ g z}).indicator 1 y *
                ENNReal.ofReal (j ‖x - y‖)) +
            ENNReal.ofReal (dyadicRectDiff Ψ N p.1 p.2 * η) ≤
            ENNReal.ofReal (dyadicRectDiff Ψ N p.1 p.2) *
              (∫⁻ x : E, ∫⁻ y : E,
                ({z : E | dyadicPt N (p.1 + 1) ≤ schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | dyadicPt N (p.2 + 1) ≤ schwarzSymm g z}).indicator 1 y *
                ENNReal.ofReal (j ‖x - y‖)) := by
          rintro ⟨i, m⟩ hmem
          simp only [S_box, Finset.mem_product, Finset.mem_Ico] at hmem
          have ha_lt_i : a < dyadicPt N (i + 1) := by
            have h1 : a ≤ dyadicPt N (i₁ N) := by
              rw [dyadicPt_apply]; dsimp only [i₁]
              rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
            exact h1.trans_lt (dyadicPt_strictMono N (Nat.lt_succ_of_le hmem.1.1))
          have hi_le_a : dyadicPt N (i + 1) ≤ a + ε := by
            have h1 : dyadicPt N (i₂ N) ≤ a + ε := by
              rw [dyadicPt_apply]; dsimp only [i₂]; rw [div_le_iff₀ (by positivity)]
              exact Nat.floor_le (by positivity)
            exact ((dyadicPt_strictMono N).monotone (Nat.succ_le_of_lt hmem.1.2)).trans h1
          have hb_lt_m : b < dyadicPt N (m + 1) := by
            have h1 : b ≤ dyadicPt N (j₁ N) := by
              rw [dyadicPt_apply]; dsimp only [j₁]
              rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
            exact h1.trans_lt (dyadicPt_strictMono N (Nat.lt_succ_of_le hmem.2.1))
          have hm_le_b : dyadicPt N (m + 1) ≤ b + ε := by
            have h1 : dyadicPt N (j₂ N) ≤ b + ε := by
              rw [dyadicPt_apply]; dsimp only [j₂]; rw [div_le_iff₀ (by positivity)]
              exact Nat.floor_le (by positivity)
            exact ((dyadicPt_strictMono N).monotone (Nat.succ_le_of_lt hmem.2.2)).trans h1
          have h_closed_le_ab :
              (∫⁻ x : E, ∫⁻ y : E,
                ({z : E | dyadicPt N (i + 1) ≤ f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | dyadicPt N (m + 1) ≤ g z}).indicator 1 y *
                ENNReal.ofReal (j ‖x - y‖)) ≤ I_orig a b :=
            lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul'
              (Set.indicator_le_indicator_of_subset
                (fun _ hz ↦ ha_lt_i.trans_le hz) (fun _ ↦ zero_le) x)
              (Set.indicator_le_indicator_of_subset
                (fun _ hz ↦ hb_lt_m.trans_le hz) (fun _ ↦ zero_le) y))
              zero_le
          have h_ab_gap_eps : I_orig a b + ENNReal.ofReal η ≤ I_star (a + ε) (b + ε) := by
            have hsub_eq : ENNReal.ofReal ((I_star (a + ε) (b + ε) - I_orig a b).toReal) =
                I_star (a + ε) (b + ε) - I_orig a b :=
              ENNReal.ofReal_toReal (tsub_le_self.trans_lt (lt_top_iff_ne_top.mpr hI_fin)).ne
            have hhalf : ENNReal.ofReal η ≤ I_star (a + ε) (b + ε) - I_orig a b := by
              rw [← hsub_eq]
              exact ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
            calc I_orig a b + ENNReal.ofReal η
                ≤ I_orig a b + (I_star (a + ε) (b + ε) - I_orig a b) := add_le_add_right hhalf _
              _ = I_star (a + ε) (b + ε) := add_tsub_cancel_of_le hm.le
          have h_eps_le_closed :
              I_star (a + ε) (b + ε) ≤
              ∫⁻ x : E, ∫⁻ y : E,
                ({z : E | dyadicPt N (i + 1) ≤ schwarzSymm f z}).indicator (1 : E → ℝ≥0∞) x *
                ({z : E | dyadicPt N (m + 1) ≤ schwarzSymm g z}).indicator 1 y *
                ENNReal.ofReal (j ‖x - y‖) :=
            lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul'
              (Set.indicator_le_indicator_of_subset
                (fun _ hz ↦ (hi_le_a.trans_lt hz).le) (fun _ ↦ zero_le) x)
              (Set.indicator_le_indicator_of_subset
                (fun _ hz ↦ (hm_le_b.trans_lt hz).le) (fun _ ↦ zero_le) y))
              zero_le
          have h_mid :=
            ((add_le_add_left h_closed_le_ab _).trans h_ab_gap_eps).trans h_eps_le_closed
          have hmul := mul_le_mul_right h_mid (ENNReal.ofReal (dyadicRectDiff Ψ N i m))
          rw [mul_add, ← ENNReal.ofReal_mul (dyadicRectDiff_nonneg hsup N i m)] at hmul
          exact hmul
        have h_rect_sum :
            (∑ p ∈ S_box, dyadicRectDiff Ψ N p.1 p.2) =
              Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₂ N)) -
              Ψ (dyadicPt N (i₂ N)) (dyadicPt N (j₁ N)) -
              Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₂ N)) +
              Ψ (dyadicPt N (i₁ N)) (dyadicPt N (j₁ N)) := by
          have hIco_i : Finset.Ico (i₁ N) (i₂ N) = Finset.range (i₂ N) \ Finset.range (i₁ N) := by
            ext k; simp [Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]; omega
          have hIco_j : Finset.Ico (j₁ N) (j₂ N) = Finset.range (j₂ N) \ Finset.range (j₁ N) := by
            ext k; simp [Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]; omega
          rw [Finset.sum_product, hIco_i, hIco_j]
          simp_rw [Finset.sum_sdiff_eq_sub (Finset.range_mono hj_le)]
          rw [Finset.sum_sub_distrib,
            Finset.sum_sdiff_eq_sub (Finset.range_mono hi_le),
            Finset.sum_sdiff_eq_sub (Finset.range_mono hi_le),
            sum_dyadicRectDiff hvan N (i₂ N) (j₂ N),
            sum_dyadicRectDiff hvan N (i₁ N) (j₂ N),
            sum_dyadicRectDiff hvan N (i₂ N) (j₁ N),
            sum_dyadicRectDiff hvan N (i₁ N) (j₁ N)]
          ring
        have h_star_mono :
            rieszFunctional (floorGridApprox Ψ N) j (schwarzSymm f) (schwarzSymm g) ≤
              rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) := by
          refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (floorGridApprox_le Ψ hvan hsup N (schwarzSymm_nonneg f x) (schwarzSymm_nonneg g y))
            (hj.1 _ (norm_nonneg _)))
        refine le_trans ?_ h_star_mono
        rw [rieszFunctional_floorGridApprox_eq hsup hj_riesz hj_raw_meas N hf.1 hg.1,
          rieszFunctional_floorGridApprox_eq hsup hj_riesz hj_raw_meas N
            (measurable_schwarzSymm f) (measurable_schwarzSymm g)]
        have hsum_all_eq : ∀ (u v : E → ℝ),
            (∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ m ∈ Finset.range ((N + 1) * 2 ^ N),
              ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
                ∫⁻ x : E, ∫⁻ y : E,
                  ({z : E | dyadicPt N (i + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) x *
                  ({z : E | dyadicPt N (m + 1) ≤ v z}).indicator 1 y *
                  ENNReal.ofReal (j ‖x - y‖)) =
            ∑ p ∈ S_all,
              ENNReal.ofReal (dyadicRectDiff Ψ N p.1 p.2) *
                ∫⁻ x : E, ∫⁻ y : E,
                  ({z : E | dyadicPt N (p.1 + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) x *
                  ({z : E | dyadicPt N (p.2 + 1) ≤ v z}).indicator 1 y *
                  ENNReal.ofReal (j ‖x - y‖) := fun u v ↦
          (Finset.sum_product (s := Finset.range ((N + 1) * 2 ^ N))
            (t := Finset.range ((N + 1) * 2 ^ N))
            (fun p : ℕ × ℕ ↦
              ENNReal.ofReal (dyadicRectDiff Ψ N p.1 p.2) *
                ∫⁻ x : E, ∫⁻ y : E,
                  ({z : E | dyadicPt N (p.1 + 1) ≤ u z}).indicator (1 : E → ℝ≥0∞) x *
                  ({z : E | dyadicPt N (p.2 + 1) ≤ v z}).indicator 1 y *
                  ENNReal.ofReal (j ‖x - y‖))).symm
        rw [hsum_all_eq f g, hsum_all_eq (schwarzSymm f) (schwarzSymm g),
          ← Finset.sum_sdiff hS_sub, ← Finset.sum_sdiff hS_sub, add_assoc]
        refine add_le_add (Finset.sum_le_sum fun (p : ℕ × ℕ) _ ↦ h_term_le p.1 p.2) ?_
        have hbox_sum := Finset.sum_le_sum h_box_gain
        rw [Finset.sum_add_distrib, ← ofReal_finset_sum_nn _ (fun (p : ℕ × ℕ) _ ↦
          mul_nonneg (dyadicRectDiff_nonneg hsup N p.1 p.2) hη_pos.le),
          ← Finset.sum_mul, h_rect_sum] at hbox_sum
        refine hbox_sum.trans' (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
        exact mul_le_mul_of_nonneg_right hc_half hη_pos.le
      -- Pass to `N → ∞` via Fatou (`lintegral_liminf_le`)
      have hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) := by
        have hcont_all : Continuous fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
          hcont.comp_continuous ((continuous_fst.max continuous_const).prodMk
            (continuous_snd.max continuous_const)) fun p ↦ ⟨le_max_right _ _, le_max_right _ _⟩
        exact hcont_all.measurable
      have h_fatou : rieszFunctional Ψ j f g ≤
          Filter.liminf (fun N : ℕ ↦ rieszFunctional (floorGridApprox Ψ N) j f g) atTop := by
        have h_prod_J : ∀ (Φ : ℝ → ℝ → ℝ),
            Measurable (fun p : E × E ↦ ENNReal.ofReal (Φ (f p.1) (g p.2) * j ‖p.1 - p.2‖)) →
            rieszFunctional Φ j f g =
              ∫⁻ p : E × E, ENNReal.ofReal (Φ (f p.1) (g p.2) * j ‖p.1 - p.2‖) :=
          fun Φ hm ↦ (lintegral_prod _ hm.aemeasurable).symm
        have hm_lim : Measurable fun p : E × E ↦
            ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) := by
          refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hj_raw_meas)
          convert hΨ_meas.comp
            ((hf.1.comp measurable_fst).prodMk (hg.1.comp measurable_snd)) using 1
          ext p; simp [max_eq_left (hf.2.1 p.1), max_eq_left (hg.2.1 p.2)]
        have hm_N : ∀ N : ℕ, Measurable fun p : E × E ↦
            ENNReal.ofReal (floorGridApprox Ψ N (f p.1) (g p.2) * j ‖p.1 - p.2‖) := by
          intro N
          have hfloor_m : Measurable (fun q : ℝ × ℝ ↦ floorGridApprox Ψ N q.1 q.2) := by
            unfold floorGridApprox
            refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
            exact (measurable_const.mul ((measurable_const.indicator
              measurableSet_Ici).comp measurable_fst)).mul
              ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)
          exact ENNReal.measurable_ofReal.comp
            ((hfloor_m.comp
              ((hf.1.comp measurable_fst).prodMk (hg.1.comp measurable_snd))).mul hj_raw_meas)
        rw [h_prod_J Ψ hm_lim]
        simp_rw [fun N ↦ h_prod_J (floorGridApprox Ψ N) (hm_N N)]
        have h_pt_lim : ∀ p : E × E,
            ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) ≤
              Filter.liminf (fun N : ℕ ↦
                ENNReal.ofReal (floorGridApprox Ψ N (f p.1) (g p.2) * j ‖p.1 - p.2‖)) atTop := by
          intro p
          have htend := ((ENNReal.continuous_ofReal.tendsto _).comp
            ((tendsto_floorGridApprox hcont hvan (hf.2.1 p.1) (hg.2.1 p.2)).mul_const
              (j ‖p.1 - p.2‖)))
          exact htend.liminf_eq.ge
        exact (lintegral_mono h_pt_lim).trans (lintegral_liminf_le hm_N)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_grid_gap
      have h_le_liminf :
          Filter.liminf (fun N : ℕ ↦ rieszFunctional (floorGridApprox Ψ N) j f g) atTop +
            ENNReal.ofReal ((c₀ / 2) * η) ≤
          rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) := by
        have h1 :
            Filter.liminf (fun N : ℕ ↦ rieszFunctional (floorGridApprox Ψ N) j f g) atTop ≤
              rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) -
                ENNReal.ofReal ((c₀ / 2) * η) := by
          refine Filter.liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [h_grid_gap] with N hN
          exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hN
        exact (add_le_add_left h1 _).trans (tsub_add_cancel_of_le
          (le_add_self.trans (hN₀ N₀ le_rfl))).le
      have h_contra := (add_le_add_left h_fatou _).trans h_le_liminf
      rw [heq] at h_contra
      have hpos_gap : (0 : ℝ≥0∞) < ENNReal.ofReal ((c₀ / 2) * η) :=
        ENNReal.ofReal_pos.mpr (mul_pos (half_pos hc₀) hη_pos)
      exact (ENNReal.lt_add_right hfin_rhs.ne hpos_gap.ne').not_ge h_contra
    -- Step 2: deduce common translation witness `x₀` from `h_I_eq`
    have h_ex_pos : ∀ (u : E → ℝ), VanishesAtInfinity u → ¬ (u =ᵐ[volume] 0) →
        ∃ t₀ : ℝ, 0 < t₀ ∧ 0 < volume {z : E | t₀ < u z} := by
      intro u hu hu_ne
      by_contra! hall
      have hnull : volume {z : E | 0 < u z} = 0 := by
        have hunion : {z : E | 0 < u z} = ⋃ n : ℕ, {z : E | ((n + 1 : ℝ))⁻¹ < u z} := by
          ext z; simp only [mem_ofPred_eq, mem_iUnion]
          exact ⟨fun hz ↦ by
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
              exact ⟨n, by simpa only [one_div] using hn⟩,
            fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
        rw [hunion]
        exact measure_iUnion_null fun n ↦ le_antisymm (hall _ (by positivity)) zero_le
      refine hu_ne (Filter.EventuallyEq.symm ?_)
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hnull
      simp only [Pi.zero_apply, mem_ofPred_eq] at hz ⊢
      exact lt_of_le_of_ne (hu.2.1 z) hz
    obtain ⟨a₀, ha₀_pos, ha₀_vol⟩ := h_ex_pos f hf hf_ne
    obtain ⟨b₀, hb₀_pos, hb₀_vol⟩ := h_ex_pos g hg hg_ne
    have h_pair_translate : ∀ {a b : ℝ}, 0 < a → 0 < b →
        0 < volume {z : E | a < f z} → 0 < volume {z : E | b < g z} →
        ∃ c : E,
          {z : E | a < f z} =ᵐ[volume]
            Metric.ball c (centeredBallRadius E (volume {z : E | a < f z}).toReal) ∧
          {z : E | b < g z} =ᵐ[volume]
            Metric.ball c (centeredBallRadius E (volume {z : E | b < g z}).toReal) := by
      intro a b ha hb hA0 hB0
      have hAfin : volume {z : E | a < f z} ≠ ⊤ := (hf.2.2 a ha).ne
      have hBfin : volume {z : E | b < g z} ≠ ⊤ := (hg.2.2 b hb).ne
      have hsA : symmetrizedBall volume {z : E | a < f z} =
          Metric.ball (0 : E) (centeredBallRadius E (volume {z : E | a < f z}).toReal) :=
        MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume
          ((volume_centeredBall ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hAfin))
      have hsB : symmetrizedBall volume {z : E | b < g z} =
          Metric.ball (0 : E) (centeredBallRadius E (volume {z : E | b < g z}).toReal) :=
        MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume
          ((volume_centeredBall ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hBfin))
      have hφ_strict : StrictAntiOn (fun r : ℝ ↦ ENNReal.ofReal (j r)) (Ici 0) :=
        fun r₁ hr₁ r₂ hr₂ hlt ↦
          (ENNReal.ofReal_lt_ofReal_iff (hj.pos hr₁)).mpr (hj.2 hr₁ hr₂ hlt)
      have hfin_set :
          (∫⁻ x in symmetrizedBall volume {z : E | a < f z},
            ∫⁻ y in symmetrizedBall volume {z : E | b < g z},
            ENNReal.ofReal (j ‖x - y‖)) < ⊤ := by
        have h_eq_I :
            (∫⁻ x in symmetrizedBall volume {z : E | a < f z},
              ∫⁻ y in symmetrizedBall volume {z : E | b < g z},
              ENNReal.ofReal (j ‖x - y‖)) = I_star a b := by
          rw [← lintegral_indicator (measurableSet_symmetrizedBall volume _)]
          refine lintegral_congr_ae ?_
          filter_upwards [setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hf ha.le] with x hx
          have hx_iff :
              x ∈ symmetrizedBall volume {z : E | a < f z} ↔ x ∈ {z : E | a < schwarzSymm f z} :=
            hx.symm
          by_cases h1 : x ∈ {z : E | a < schwarzSymm f z}
          · simp only [hx_iff, h1, indicator_of_mem, Pi.one_apply, one_mul]
            rw [← lintegral_indicator (measurableSet_symmetrizedBall volume _)]
            refine lintegral_congr_ae ?_
            filter_upwards [setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hg hb.le] with y hy
            have hy_iff :
                y ∈ symmetrizedBall volume {z : E | b < g z} ↔ y ∈ {z : E | b < schwarzSymm g z} :=
              hy.symm
            by_cases h2 : y ∈ {z : E | b < schwarzSymm g z} <;> simp [hy_iff, h2]
          · simp [hx_iff, h1]
        rw [h_eq_I, lt_top_iff_ne_top]
        exact h_I_star_fin ha hb
      have heq_set :
          (∫⁻ x in {z : E | a < f z}, ∫⁻ y in {z : E | b < g z}, ENNReal.ofReal (j ‖x - y‖)) =
          ∫⁻ x in symmetrizedBall volume {z : E | a < f z},
            ∫⁻ y in symmetrizedBall volume {z : E | b < g z}, ENNReal.ofReal (j ‖x - y‖) := by
        rw [← lintegral_indicator (measurableSet_lt measurable_const hf.1),
          ← lintegral_indicator (measurableSet_symmetrizedBall volume _)]
        have h1 : I_orig a b =
            ∫⁻ x : E, ({z : E | a < f z}).indicator
              (fun x' ↦ ∫⁻ y in {z : E | b < g z}, ENNReal.ofReal (j ‖x' - y‖)) x := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : a < f x
          · simp only [mem_ofPred_eq, hx, indicator_of_mem, Pi.one_apply, one_mul]
            rw [← lintegral_indicator (measurableSet_lt measurable_const hg.1)]
            exact lintegral_congr fun y ↦ by by_cases hy : b < g y <;> simp [hy]
          · simp [hx]
        have h2 : I_star a b =
            ∫⁻ x : E, (symmetrizedBall volume {z : E | a < f z}).indicator
              (fun x' ↦ ∫⁻ y in symmetrizedBall volume {z : E | b < g z},
                ENNReal.ofReal (j ‖x' - y‖)) x := by
          refine lintegral_congr_ae ?_
          filter_upwards [setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hf ha.le] with x hx
          have hx_iff :
              x ∈ symmetrizedBall volume {z : E | a < f z} ↔ x ∈ {z : E | a < schwarzSymm f z} :=
            hx.symm
          by_cases h1' : x ∈ {z : E | a < schwarzSymm f z}
          · simp only [hx_iff, h1', indicator_of_mem]
            rw [← lintegral_indicator (measurableSet_symmetrizedBall volume _)]
            refine lintegral_congr_ae ?_
            filter_upwards [setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hg hb.le] with y hy
            have hy_iff :
                y ∈ symmetrizedBall volume {z : E | b < g z} ↔ y ∈ {z : E | b < schwarzSymm g z} :=
              hy.symm
            by_cases h2' : y ∈ {z : E | b < schwarzSymm g z} <;> simp [hy_iff, h2']
          · simp [hx_iff, h1']
        rw [← h1, ← h2]
        exact h_I_eq ha hb
      obtain ⟨c, hAc, hBc⟩ := MeasureTheory.lintegral_indicator_riesz_eq_iff
        (measurableSet_lt measurable_const hf.1).nullMeasurableSet
        (measurableSet_lt measurable_const hg.1).nullMeasurableSet
        hA0 hAfin hB0 hBfin hφ_strict (fun _ ↦ rfl) hfin_set |>.mp heq_set
      rw [hsA, MeasureTheory.image_add_ball_zero] at hAc
      rw [hsB, MeasureTheory.image_add_ball_zero] at hBc
      exact ⟨c, hAc, hBc⟩
    obtain ⟨x₀, _, hB₀_x₀⟩ := h_pair_translate ha₀_pos hb₀_pos ha₀_vol hb₀_vol
    have hrB₀_pos : 0 < centeredBallRadius E (volume {z : E | b₀ < g z}).toReal :=
      centeredBallRadius_pos (ENNReal.toReal_pos hb₀_vol.ne' (hg.2.2 b₀ hb₀_pos).ne)
    have hrA₀_pos : 0 < centeredBallRadius E (volume {z : E | a₀ < f z}).toReal :=
      centeredBallRadius_pos (ENNReal.toReal_pos ha₀_vol.ne' (hf.2.2 a₀ ha₀_pos).ne)
    have h_level_f : ∀ a : ℝ, 0 < a →
        {z : E | a < f z} =ᵐ[volume] {z : E | a < schwarzSymm f (z - x₀)} := by
      intro a ha
      have hAfin : volume {z : E | a < f z} ≠ ⊤ := (hf.2.2 a ha).ne
      have hsA : symmetrizedBall volume {z : E | a < f z} =
          Metric.ball (0 : E) (centeredBallRadius E (volume {z : E | a < f z}).toReal) :=
        MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume
          ((volume_centeredBall ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hAfin))
      have h_shift : {z : E | a < schwarzSymm f (z - x₀)} =ᵐ[volume]
          Metric.ball x₀ (centeredBallRadius E (volume {z : E | a < f z}).toReal) := by
        have hpre := (measurePreserving_sub_right (volume : Measure E) x₀).quasiMeasurePreserving
          |>.preimage_ae_eq (setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hf ha.le)
        have hball : (fun z : E ↦ z - x₀) ⁻¹' symmetrizedBall volume {z : E | a < f z} =
            Metric.ball x₀ (centeredBallRadius E (volume {z : E | a < f z}).toReal) := by
          ext z; simp [hsA, Metric.mem_ball, dist_eq_norm]
        have hball_ae :
            ((fun z : E ↦ z - x₀) ⁻¹' symmetrizedBall volume {z : E | a < f z}) =ᵐ[volume]
              Metric.ball x₀ (centeredBallRadius E (volume {z : E | a < f z}).toReal) :=
          Filter.Eventually.of_forall fun z ↦ by rw [hball]
        exact hpre.trans hball_ae
      rcases eq_or_lt_of_le (bot_le : 0 ≤ volume {z : E | a < f z}) with hvol0 | hvol_pos
      · have h_lhs0 : ({z : E | a < f z} : Set E) =ᵐ[volume] (∅ : Set E) := by
          rw [Filter.eventuallyEqSet_iff, ae_iff]; simpa using hvol0.symm
        have h_rhs0 :
            Metric.ball x₀ (centeredBallRadius E (volume {z : E | a < f z}).toReal) = ∅ := by
          have hr0 : centeredBallRadius E (volume {z : E | a < f z}).toReal = 0 := by
            rw [show volume {z : E | a < f z} = 0 from hvol0.symm, ENNReal.toReal_zero]
            have hspec := centeredBallRadius_spec (E := E) le_rfl
            by_contra hne
            have hpos := lt_of_le_of_ne hspec.1 (Ne.symm hne)
            have hbp : 0 < volume (centeredBall E 0) :=
              Metric.measure_ball_pos volume (0 : E) hpos
            rw [hspec.2, ENNReal.ofReal_zero] at hbp
            exact lt_irrefl 0 hbp
          rw [hr0, Metric.ball_zero]
        have h_rhs_ae :
            (Metric.ball x₀ (centeredBallRadius E (volume {z : E | a < f z}).toReal) : Set E) =ᵐ[
              volume] (∅ : Set E) :=
          Filter.Eventually.of_forall fun z ↦ by simp [h_rhs0]
        exact h_lhs0.trans (h_rhs_ae.symm.trans h_shift.symm)
      · obtain ⟨c, hAc, hBc⟩ := h_pair_translate ha hb₀_pos hvol_pos hb₀_vol
        have hcx₀ : c = x₀ := ball_eq_of_ae_eq hrB₀_pos c x₀ (hBc.symm.trans hB₀_x₀)
        rw [hcx₀] at hAc
        exact hAc.trans h_shift.symm
    obtain ⟨x₁, hA₀_x₁, hB₀_x₁⟩ := h_pair_translate ha₀_pos hb₀_pos ha₀_vol hb₀_vol
    have h_level_g : ∀ b : ℝ, 0 < b →
        {z : E | b < g z} =ᵐ[volume] {z : E | b < schwarzSymm g (z - x₀)} := by
      intro b hb
      have hBfin : volume {z : E | b < g z} ≠ ⊤ := (hg.2.2 b hb).ne
      have hsB : symmetrizedBall volume {z : E | b < g z} =
          Metric.ball (0 : E) (centeredBallRadius E (volume {z : E | b < g z}).toReal) :=
        MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume
          ((volume_centeredBall ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hBfin))
      have h_shift : {z : E | b < schwarzSymm g (z - x₀)} =ᵐ[volume]
          Metric.ball x₀ (centeredBallRadius E (volume {z : E | b < g z}).toReal) := by
        have hpre := (measurePreserving_sub_right (volume : Measure E) x₀).quasiMeasurePreserving
          |>.preimage_ae_eq (setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hg hb.le)
        have hball : (fun z : E ↦ z - x₀) ⁻¹' symmetrizedBall volume {z : E | b < g z} =
            Metric.ball x₀ (centeredBallRadius E (volume {z : E | b < g z}).toReal) := by
          ext z; simp [hsB, Metric.mem_ball, dist_eq_norm]
        have hball_ae :
            ((fun z : E ↦ z - x₀) ⁻¹' symmetrizedBall volume {z : E | b < g z}) =ᵐ[volume]
              Metric.ball x₀ (centeredBallRadius E (volume {z : E | b < g z}).toReal) :=
          Filter.Eventually.of_forall fun z ↦ by rw [hball]
        exact hpre.trans hball_ae
      rcases eq_or_lt_of_le (bot_le : 0 ≤ volume {z : E | b < g z}) with hvol0 | hvol_pos
      · have h_lhs0 : ({z : E | b < g z} : Set E) =ᵐ[volume] (∅ : Set E) := by
          rw [Filter.eventuallyEqSet_iff, ae_iff]; simpa using hvol0.symm
        have h_rhs0 :
            Metric.ball x₀ (centeredBallRadius E (volume {z : E | b < g z}).toReal) = ∅ := by
          have hr0 : centeredBallRadius E (volume {z : E | b < g z}).toReal = 0 := by
            rw [show volume {z : E | b < g z} = 0 from hvol0.symm, ENNReal.toReal_zero]
            have hspec := centeredBallRadius_spec (E := E) le_rfl
            by_contra hne
            have hpos := lt_of_le_of_ne hspec.1 (Ne.symm hne)
            have hbp : 0 < volume (centeredBall E 0) :=
              Metric.measure_ball_pos volume (0 : E) hpos
            rw [hspec.2, ENNReal.ofReal_zero] at hbp
            exact lt_irrefl 0 hbp
          rw [hr0, Metric.ball_zero]
        have h_rhs_ae :
            (Metric.ball x₀ (centeredBallRadius E (volume {z : E | b < g z}).toReal) : Set E) =ᵐ[
              volume] (∅ : Set E) :=
          Filter.Eventually.of_forall fun z ↦ by simp [h_rhs0]
        exact h_lhs0.trans (h_rhs_ae.symm.trans h_shift.symm)
      · obtain ⟨c, hAc, hBc⟩ := h_pair_translate ha₀_pos hb ha₀_vol hvol_pos
        have hcx₀ : c = x₀ := by
          have hcx₁ : c = x₁ := ball_eq_of_ae_eq hrA₀_pos c x₁ (hAc.symm.trans hA₀_x₁)
          have hx₁x₀ : x₁ = x₀ := ball_eq_of_ae_eq hrB₀_pos x₁ x₀ (hB₀_x₁.symm.trans hB₀_x₀)
          exact hcx₁.trans hx₁x₀
        rw [hcx₀] at hBc
        exact hBc.trans h_shift.symm
    have h_ae_eq_of_levels : ∀ (u v : E → ℝ), (∀ z, 0 ≤ u z) → (∀ z, 0 ≤ v z) →
        (∀ q : ℚ, 0 < q → {z : E | (q : ℝ) < u z} =ᵐ[volume] {z : E | (q : ℝ) < v z}) →
        u =ᵐ[volume] v := by
      intro u v hu_nn hv_nn hq
      have hall_q : ∀ᵐ z ∂volume, ∀ q : ℚ, 0 < q → ((q : ℝ) < u z ↔ (q : ℝ) < v z) := by
        rw [ae_all_iff]
        intro q
        by_cases hqp : 0 < q
        · filter_upwards [hq q hqp] with z hz _
          exact hz
        · filter_upwards with _ h; exact False.elim (hqp h)
      filter_upwards [hall_q] with z hz
      refine le_antisymm ?_ ?_
      · refine le_of_forall_lt_rat_imp_le fun q hq_lt ↦ ?_
        have hqp : 0 < q := by exact_mod_cast (hv_nn z).trans_lt hq_lt
        exact not_lt.mp fun hlt ↦ not_lt.mpr hq_lt.le ((hz q hqp).mp hlt)
      · refine le_of_forall_lt_rat_imp_le fun q hq_lt ↦ ?_
        have hqp : 0 < q := by exact_mod_cast (hu_nn z).trans_lt hq_lt
        exact not_lt.mp fun hlt ↦ not_lt.mpr hq_lt.le ((hz q hqp).mpr hlt)
    exact ⟨x₀,
      h_ae_eq_of_levels f (fun x ↦ schwarzSymm f (x - x₀)) hf.2.1 (fun _ ↦ schwarzSymm_nonneg f _)
        (fun q hq ↦ h_level_f q (by exact_mod_cast hq)),
      h_ae_eq_of_levels g (fun y ↦ schwarzSymm g (y - x₀)) hg.2.1 (fun _ ↦ schwarzSymm_nonneg g _)
        (fun q hq ↦ h_level_g q (by exact_mod_cast hq))⟩
  · rintro ⟨x₀, hf_eq, hg_eq⟩
    rw [rieszFunctional_congr_ae hf_eq hg_eq, rieszFunctional_translate]

end RieszSupermodularTheorem2

end Papers.arxiv_0903_2821
