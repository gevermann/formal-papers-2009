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

public import Papers.arxiv_0903_2821.Defs

import PaperLib.MeasureTheory.Function.RieszRearrangement
import PaperLib.MeasureTheory.Function.RieszRearrangementEquality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Two-Function Riesz Rearrangement Inequality for Supermodular Integrands

Formalizes `[c4, Theorem 1]` (Burchard–Hajaiej 2006) as cited in Section 3 (`\label{eq33}`) of
Hichem Hajaiej, *"Balls are maximizers of the Riesz-type functionals with supermodular integrands"*
(`arXiv:0903.2821v1`), proved unconditionally from the $n$-dimensional set Riesz rearrangement
inequality (`MeasureTheory.lintegral_indicator_riesz_le_symmetrizedBall`):

For any jointly continuous supermodular integrand `Ψ : ℝ → ℝ → ℝ` on `[0, ∞) × [0, ∞)`
vanishing at hyperplanes, any Riesz kernel `j`, and any `f, g ∈ F_n` (`VanishesAtInfinity`),
$$J(f, g) \le J(f^*, g^*).$$

## Main declarations

* `Papers.«arxiv-0903.2821».setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd`: pointwise superlevel
  set identity `{x | t < schwarzSymm f x} = symmetrizedBall volume {x | t < f x}` for bounded `f`.
* `Papers.«arxiv-0903.2821».setOf_lt_schwarzSymm_ae_eq_symmetrizedBall`: almost-everywhere
  superlevel set identity for `VanishesAtInfinity f` when `[Nontrivial E]`.
* `Papers.«arxiv-0903.2821».lintegral_indicator_riesz_kernel_le`: set Riesz rearrangement
  inequality for a general Riesz kernel `j`.
* `Papers.«arxiv-0903.2821».rieszFunctional_le_schwarzRearrangement`: equation (3.3) /
  `[c4, Theorem 1]`.

## Source correspondence

* Section 3, Part 1, equation (3.3) (`main.tex`, lines 244–247).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section SuperlevelAndSetKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- For a bounded nonnegative function `f ≤ M` and `t ≥ 0`, `{x | t < schwarzSymm f x}` equals
`symmetrizedBall volume {x | t < f x}` pointwise everywhere. -/
lemma setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd {f : E → ℝ} {M : ℝ}
    (hf_nn : ∀ x : E, 0 ≤ f x) (hf_bdd : ∀ x : E, f x ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    {x : E | t < schwarzSymm f x} = symmetrizedBall volume {x : E | t < f x} := by
  ext x
  simp only [mem_ofPred_eq, schwarzSymm_def, mem_symmetrizedBall_iff]
  have hfin : TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (f z)) x ≠ ⊤ :=
    ((schwarzRearrangement_ofReal_le_of_le_const hf_bdd x).trans_lt ENNReal.ofReal_lt_top).ne
  have hset : {y : E | ENNReal.ofReal t < ENNReal.ofReal (f y)} = {y : E | t < f y} := by
    ext y
    simp only [mem_ofPred_eq]
    exact ⟨fun h ↦ (ENNReal.ofReal_lt_iff_lt_toReal ht ENNReal.ofReal_ne_top).mp h
        |>.trans_eq (ENNReal.toReal_ofReal (hf_nn y)),
      fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt h)).mpr h⟩
  rw [← ENNReal.ofReal_lt_iff_lt_toReal ht hfin, TauCeti.lt_schwarzRearrangement_iff, hset]

/-- For `[Nontrivial E]`, `VanishesAtInfinity f`, and `t ≥ 0`, `{x | t < schwarzSymm f x}`
agrees almost everywhere with `symmetrizedBall volume {x | t < f x}`. -/
lemma setOf_lt_schwarzSymm_ae_eq_symmetrizedBall [Nontrivial E] {f : E → ℝ}
    (hf : VanishesAtInfinity f) {t : ℝ} (ht : 0 ≤ t) :
    {x : E | t < schwarzSymm f x} =ᵐ[volume] symmetrizedBall volume {x : E | t < f x} := by
  have h0 : ({0} : Set E)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton (0 : E)
  filter_upwards [h0] with x hx
  have hx_ne : x ≠ 0 := hx
  have hfin := hf.schwarzRearrangement_ne_top hx_ne
  simp only [schwarzSymm_def, mem_symmetrizedBall_iff]
  have hset : {y : E | ENNReal.ofReal t < ENNReal.ofReal (f y)} = {y : E | t < f y} := by
    ext y
    simp only [mem_ofPred_eq]
    exact ⟨fun h ↦ (ENNReal.ofReal_lt_iff_lt_toReal ht ENNReal.ofReal_ne_top).mp h
        |>.trans_eq (ENNReal.toReal_ofReal (hf.2.1 y)),
      fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt h)).mpr h⟩
  rw [← ENNReal.ofReal_lt_iff_lt_toReal ht hfin,
    TauCeti.lt_schwarzRearrangement_iff, hset]

private lemma superlevel_kernel_ae_eq_ball_or_univ [Nontrivial E] {j : ℝ → ℝ}
    (hj : IsRieszKernel j) (r : ℝ) :
    let K := {z : E | r < j ‖z‖}
    (K = univ) ∨ (∃ R : ℝ, 0 ≤ R ∧ K =ᵐ[volume] Metric.ball (0 : E) R) := by
  intro K
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ r < j s}
  by_cases hS_empty : S = ∅
  · refine Or.inr ⟨0, le_rfl, ?_⟩
    rw [Metric.ball_zero]
    have hemp : K = ∅ := by
      ext z
      simp only [K, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      by_contra! hlt
      have hmem : ‖z‖ ∈ S := ⟨norm_nonneg z, hlt⟩
      rw [hS_empty] at hmem
      exact hmem
    rw [hemp]
  · by_cases hS_bdd : BddAbove S
    · obtain ⟨s₀, hs₀⟩ := nonempty_iff_ne_empty.2 hS_empty
      let R : ℝ := sSup S
      have hR_nn : 0 ≤ R := hs₀.1.trans (le_csSup hS_bdd hs₀)
      have hsub2 : K ⊆ Metric.closedBall (0 : E) R := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_csSup hS_bdd ⟨norm_nonneg z, hz⟩
      have hsub1 : Metric.ball (0 : E) R ⊆ K := fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        obtain ⟨s, hsS, hzs⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ hz
        exact hsS.2.trans_le (hj.2 (norm_nonneg z) hsS.1 hzs.le)
      refine Or.inr ⟨R, hR_nn, (ae_eq_of_subset_of_measure_ge hsub1
        ((measure_mono hsub2).trans_eq (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 R))
        isOpen_ball.nullMeasurableSet ((measure_mono hsub2).trans_lt (by
          rw [Measure.addHaar_closedBall_eq_addHaar_ball]
          exact measure_ball_lt_top)).ne).symm⟩
    · refine Or.inl (eq_univ_iff_forall.2 fun z ↦ ?_)
      obtain ⟨s, hsS, hzs⟩ := (not_bddAbove_iff.1 hS_bdd) ‖z‖
      exact hsS.2.trans_le (hj.2 (norm_nonneg z) hsS.1 hzs.le)

/-- **Set Riesz rearrangement inequality with a general Riesz kernel `j`**: for any measurable
sets `A, B : Set E` and any Riesz kernel `j`,
`∫⁻ x, ∫⁻ y, A.indicator 1 x * B.indicator 1 y * ENNReal.ofReal (j ‖x - y‖)` increases under
replacing `A, B` by `symmetrizedBall volume A` and `symmetrizedBall volume B`. -/
theorem lintegral_indicator_riesz_kernel_le {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {j : ℝ → ℝ} (hj : IsRieszKernel j) :
    (∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * B.indicator 1 y * ENNReal.ofReal (j ‖x - y‖)) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        (symmetrizedBall volume A).indicator (1 : E → ℝ≥0∞) x *
        (symmetrizedBall volume B).indicator 1 y * ENNReal.ofReal (j ‖x - y‖) := by
  by_cases hsub : Subsingleton E
  · have hsymm_sub : ∀ S : Set E, symmetrizedBall volume S = S := fun S ↦ by
      ext x
      rw [Subsingleton.elim x 0]
      simp only [mem_symmetrizedBall_iff, norm_zero, Metric.ball_zero, measure_empty]
      constructor
      · intro hpos
        by_contra hnot
        have hemp : S = ∅ := by ext y; rw [Subsingleton.elim y 0]; simp [hnot]
        rw [hemp, measure_empty] at hpos
        exact lt_irrefl 0 hpos
      · intro hx0
        have huniv : S = univ := by ext y; rw [Subsingleton.elim y 0]; simp [hx0]
        rw [huniv]
        exact (isOpen_ball.measure_pos volume ⟨(0 : E), Metric.mem_ball_self zero_lt_one⟩).trans_le
          (measure_mono (subset_univ _))
    rw [hsymm_sub A, hsymm_sub B]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hj_anti : Antitone fun t : ℝ ↦ j (max t 0) := fun a b hab ↦
      hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have hj_meas : Measurable fun z : E ↦ j ‖z‖ := by
      have : (fun z : E ↦ j ‖z‖) = fun z : E ↦ j (max ‖z‖ 0) :=
        funext fun z ↦ by rw [max_eq_left (norm_nonneg z)]
      rw [this]
      exact hj_anti.measurable.comp measurable_norm
    have hlayer : ∀ z : E, ENNReal.ofReal (j ‖z‖) =
        ∫⁻ r in Ioi (0 : ℝ), ({w : E | r < j ‖w‖}).indicator (1 : E → ℝ≥0∞) z := fun z ↦ by
      have hm : MeasurableSet {s : ℝ | s < j ‖z‖} := measurableSet_Iio
      have hcongr : (∫⁻ r in Ioi (0 : ℝ), ({w : E | r < j ‖w‖}).indicator (1 : E → ℝ≥0∞) z) =
          ∫⁻ r in Ioi (0 : ℝ), ({s : ℝ | s < j ‖z‖}).indicator (1 : ℝ → ℝ≥0∞) r :=
        setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          by_cases hr : r < j ‖z‖ <;> simp [hr]
      rw [hcongr, lintegral_indicator_one hm, Measure.restrict_apply hm]
      have hinter : {s : ℝ | s < j ‖z‖} ∩ Ioi (0 : ℝ) = Ioo 0 (j ‖z‖) := by
        ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]; tauto
      rw [hinter, Real.volume_Ioo, sub_zero]
    have h_tonelli : ∀ (X Y : Set E), MeasurableSet X → MeasurableSet Y →
        (∫⁻ x : E, ∫⁻ y : E,
          X.indicator (1 : E → ℝ≥0∞) x * Y.indicator 1 y * ENNReal.ofReal (j ‖x - y‖)) =
          ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ y : E,
            X.indicator (1 : E → ℝ≥0∞) x *
            ({w : E | r < j ‖w‖}).indicator 1 (x - y) * Y.indicator 1 y := by
      intro X Y hX hY
      let F : (E × E) × ℝ → ℝ≥0∞ := fun q ↦
        X.indicator (1 : E → ℝ≥0∞) q.1.1 *
        ({w : E | q.2 < j ‖w‖}).indicator 1 (q.1.1 - q.1.2) * Y.indicator 1 q.1.2
      have hF_meas : Measurable F := by
        have hK_set : MeasurableSet {q : (E × E) × ℝ | q.2 < j ‖q.1.1 - q.1.2‖} :=
          measurableSet_lt measurable_snd
            (hj_meas.comp ((measurable_fst.comp measurable_fst).sub
              (measurable_snd.comp measurable_fst)))
        have hK_ind : Measurable fun q : (E × E) × ℝ ↦
            ({w : E | q.2 < j ‖w‖}).indicator (1 : E → ℝ≥0∞) (q.1.1 - q.1.2) := by
          have : (fun q : (E × E) × ℝ ↦
              ({w : E | q.2 < j ‖w‖}).indicator (1 : E → ℝ≥0∞) (q.1.1 - q.1.2)) =
              {q : (E × E) × ℝ | q.2 < j ‖q.1.1 - q.1.2‖}.indicator 1 := by
            ext q
            by_cases hq : q.2 < j ‖q.1.1 - q.1.2‖ <;> simp [hq]
          rw [this]
          exact measurable_const.indicator hK_set
        exact (((measurable_const.indicator hX).comp (measurable_fst.comp measurable_fst)).mul
          hK_ind).mul ((measurable_const.indicator hY).comp (measurable_snd.comp measurable_fst))
      have hG_lhs : Measurable fun p : E × E ↦
          X.indicator (1 : E → ℝ≥0∞) p.1 * Y.indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖) :=
        (((measurable_const.indicator hX).comp measurable_fst).mul
          ((measurable_const.indicator hY).comp measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (hj_meas.comp (measurable_fst.sub measurable_snd)))
      rw [(lintegral_prod _ hG_lhs.aemeasurable).symm]
      have hpt : ∀ p : E × E,
          X.indicator (1 : E → ℝ≥0∞) p.1 * Y.indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖) =
            ∫⁻ r in Ioi (0 : ℝ), F (p, r) := fun p ↦ by
        rw [hlayer (p.1 - p.2)]
        have hm_r : Measurable fun r : ℝ ↦
            ({w : E | r < j ‖w‖}).indicator (1 : E → ℝ≥0∞) (p.1 - p.2) := by
          have heq : (fun r : ℝ ↦ ({w : E | r < j ‖w‖}).indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) =
              {r : ℝ | r < j ‖p.1 - p.2‖}.indicator 1 := by
            ext r; by_cases hr : r < j ‖p.1 - p.2‖ <;> simp [hr]
          rw [heq]; exact measurable_const.indicator measurableSet_Iio
        rw [← lintegral_const_mul _ hm_r]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        dsimp only [F]
        ring
      rw [lintegral_congr hpt, lintegral_lintegral_swap hF_meas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← lintegral_prod (fun x : E × E ↦ F (x, r))
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable]
    rw [h_tonelli A B hA hB,
      h_tonelli (symmetrizedBall volume A) (symmetrizedBall volume B)
        (measurableSet_symmetrizedBall volume A) (measurableSet_symmetrizedBall volume B)]
    refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦ ?_
    let K : Set E := {w : E | r < j ‖w‖}
    have hK_meas : MeasurableSet K := measurableSet_lt measurable_const hj_meas
    have hle := lintegral_indicator_riesz_le_symmetrizedBall
      hA.nullMeasurableSet hK_meas.nullMeasurableSet hB.nullMeasurableSet
    rcases superlevel_kernel_ae_eq_ball_or_univ (E := E) hj r with hK_univ | ⟨R, _, hK_ball⟩
    · have hKs : symmetrizedBall (volume : Measure E) K = univ :=
        symmetrizedBall_eq_univ_of_measure_eq_top (volume : Measure E)
          (by change (volume : Measure E) {z : E | r < j ‖z‖} = ⊤
              rw [hK_univ]; exact measure_univ_of_isAddLeftInvariant (volume : Measure E))
      exact hle.trans_eq (by rw [hKs, hK_univ])
    · have hKs_ball : symmetrizedBall volume K = Metric.ball (0 : E) R :=
        symmetrizedBall_eq_ball_of_measure_ball_eq volume (measure_congr hK_ball).symm
      have hKs_ae : symmetrizedBall volume K =ᵐ[volume] K := hKs_ball ▸ hK_ball.symm
      refine hle.trans_eq ?_
      refine lintegral_congr_ae (.of_forall fun x ↦ lintegral_congr_ae ?_)
      filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure E)
        x).quasiMeasurePreserving.preimage_ae_eq hKs_ae] with y hy
      by_cases hmem : x - y ∈ symmetrizedBall volume K
      · have hmem' : x - y ∈ K := hy.mp hmem
        simp [K, hmem, hmem']
      · have hmem' : x - y ∉ K := fun h ↦ hmem (hy.mpr h)
        simp [K, hmem, hmem']

end SuperlevelAndSetKernel

section DyadicGridApproximation

private lemma ofReal_finset_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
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

/-- Dyadic grid point `g_N(i) = i / 2^N`. -/
def dyadicPt (N i : ℕ) : ℝ := (i : ℝ) / (2 : ℝ) ^ N

/-- Definitional unfolding of `dyadicPt`. -/
theorem dyadicPt_def : dyadicPt = fun (N i : ℕ) ↦ (i : ℝ) / (2 : ℝ) ^ N := rfl

/-- Pointwise evaluation of `dyadicPt`. -/
theorem dyadicPt_apply (N i : ℕ) : dyadicPt N i = (i : ℝ) / (2 : ℝ) ^ N := rfl

lemma dyadicPt_zero (N : ℕ) : dyadicPt N 0 = 0 := by simp [dyadicPt_apply]

lemma dyadicPt_nonneg (N i : ℕ) : 0 ≤ dyadicPt N i := by
  rw [dyadicPt_apply]; positivity

lemma dyadicPt_strictMono (N : ℕ) : StrictMono (dyadicPt N) := fun i j hij ↦ by
  rw [dyadicPt_apply, dyadicPt_apply]
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

/-- 2D rectangle increment `Δ_N(i, j)` of `Ψ` on `[g_N(i), g_N(i+1)] × [g_N(j), g_N(j+1)]`. -/
def dyadicRectDiff (Ψ : ℝ → ℝ → ℝ) (N i j : ℕ) : ℝ :=
  Ψ (dyadicPt N (i + 1)) (dyadicPt N (j + 1)) -
  Ψ (dyadicPt N (i + 1)) (dyadicPt N j) -
  Ψ (dyadicPt N i) (dyadicPt N (j + 1)) +
  Ψ (dyadicPt N i) (dyadicPt N j)

lemma dyadicRectDiff_nonneg {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ) (N i j : ℕ) :
    0 ≤ dyadicRectDiff Ψ N i j :=
  hsup.diff_nonneg (dyadicPt_nonneg N i) ((dyadicPt_strictMono N (Nat.lt_succ_self i)).le)
    (dyadicPt_nonneg N j) ((dyadicPt_strictMono N (Nat.lt_succ_self j)).le)

/-- 2D telescoping sum of `dyadicRectDiff` over `Finset.range p ×ˢ Finset.range q`. -/
lemma sum_dyadicRectDiff {Ψ : ℝ → ℝ → ℝ} (hvan : VanishesAtHyperplanes Ψ) (N p q : ℕ) :
    (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, dyadicRectDiff Ψ N i j) =
      Ψ (dyadicPt N p) (dyadicPt N q) := by
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range q, dyadicRectDiff Ψ N i j) =
        (Ψ (dyadicPt N (i + 1)) (dyadicPt N q) - Ψ (dyadicPt N i) (dyadicPt N q)) -
        (Ψ (dyadicPt N (i + 1)) 0 - Ψ (dyadicPt N i) 0) := fun i ↦ by
    have hterm : ∀ j : ℕ, dyadicRectDiff Ψ N i j =
        (Ψ (dyadicPt N (i + 1)) (dyadicPt N (j + 1)) - Ψ (dyadicPt N i) (dyadicPt N (j + 1))) -
        (Ψ (dyadicPt N (i + 1)) (dyadicPt N j) - Ψ (dyadicPt N i) (dyadicPt N j)) := fun j ↦ by
      dsimp only [dyadicRectDiff]; ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j ↦
      Ψ (dyadicPt N (i + 1)) (dyadicPt N j) - Ψ (dyadicPt N i) (dyadicPt N j)), dyadicPt_zero]
  simp_rw [hinner, hvan.1 _ (dyadicPt_nonneg N _), sub_zero]
  rw [Finset.sum_range_sub (fun i ↦ Ψ (dyadicPt N i) (dyadicPt N q)), dyadicPt_zero,
    hvan.2 _ (dyadicPt_nonneg N q), sub_zero]

/-- Grid step approximation `Ψ_N(u, v)` on `[0, N + 1]²`. -/
def dyadicGridApprox (Ψ : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ j ∈ Finset.range ((N + 1) * 2 ^ N),
    dyadicRectDiff Ψ N i j *
      ({x : ℝ | dyadicPt N i < x}).indicator (1 : ℝ → ℝ) u *
      ({y : ℝ | dyadicPt N j < y}).indicator (1 : ℝ → ℝ) v

/-- Number of dyadic grid nodes `dyadicPt N i` (`0 ≤ i < (N + 1) * 2^N`) strictly less than `u`. -/
def dyadicIndex (N : ℕ) (u : ℝ) : ℕ :=
  ((Finset.range ((N + 1) * 2 ^ N)).filter (fun i ↦ dyadicPt N i < u)).card

lemma filter_dyadicPt_lt_eq_range (N : ℕ) (u : ℝ) :
    (Finset.range ((N + 1) * 2 ^ N)).filter (fun i ↦ dyadicPt N i < u) =
      Finset.range (dyadicIndex N u) := by
  let S := (Finset.range ((N + 1) * 2 ^ N)).filter (fun i ↦ dyadicPt N i < u)
  have hdown : ∀ ⦃a b : ℕ⦄, b ∈ S → a ≤ b → a ∈ S := fun a b hb hab ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨hab.trans_lt hb.1, ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb.2
    · exact (dyadicPt_strictMono N hlt).trans hb.2
  ext k
  simp only [Finset.mem_range, dyadicIndex]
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

lemma dyadicGridApprox_eq (Ψ : ℝ → ℝ → ℝ) (hvan : VanishesAtHyperplanes Ψ)
    (N : ℕ) (u v : ℝ) :
    dyadicGridApprox Ψ N u v =
      Ψ (dyadicPt N (dyadicIndex N u)) (dyadicPt N (dyadicIndex N v)) := by
  unfold dyadicGridApprox
  have h1 : ∀ i j : ℕ,
      dyadicRectDiff Ψ N i j *
        ({x : ℝ | dyadicPt N i < x}).indicator (1 : ℝ → ℝ) u *
        ({y : ℝ | dyadicPt N j < y}).indicator (1 : ℝ → ℝ) v =
      if dyadicPt N i < u then
        (if dyadicPt N j < v then dyadicRectDiff Ψ N i j else 0) else 0 := fun i j ↦ by
    by_cases hi : dyadicPt N i < u <;> by_cases hj : dyadicPt N j < v <;> simp [hi, hj]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range ((N + 1) * 2 ^ N),
        if dyadicPt N j < v then dyadicRectDiff Ψ N i j else 0) =
      ∑ j ∈ Finset.range (dyadicIndex N v), dyadicRectDiff Ψ N i j := fun i ↦ by
    rw [← Finset.sum_filter, filter_dyadicPt_lt_eq_range]
  have houter : ∀ i : ℕ,
      (∑ j ∈ Finset.range ((N + 1) * 2 ^ N),
        if dyadicPt N i < u then
          (if dyadicPt N j < v then dyadicRectDiff Ψ N i j else 0) else 0) =
      if dyadicPt N i < u then
        ∑ j ∈ Finset.range (dyadicIndex N v), dyadicRectDiff Ψ N i j else 0 := fun i ↦ by
    by_cases hi : dyadicPt N i < u <;> simp [hi, hinner]
  simp_rw [h1, houter]
  rw [← Finset.sum_filter, filter_dyadicPt_lt_eq_range]
  exact sum_dyadicRectDiff hvan N (dyadicIndex N u) (dyadicIndex N v)

lemma dyadicPt_dyadicIndex_bounds {N : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (huN : u ≤ N + 1) :
    u ≤ dyadicPt N (dyadicIndex N u) ∧ dyadicPt N (dyadicIndex N u) ≤ u + (2 : ℝ)⁻¹ ^ N := by
  let K := (N + 1) * 2 ^ N
  let p := dyadicIndex N u
  have hp_le : p ≤ K := by
    simpa [p, dyadicIndex, K] using
      Finset.card_filter_le (Finset.range K) (fun i ↦ dyadicPt N i < u)
  have hmem_iff : ∀ i < K, i < p ↔ dyadicPt N i < u := fun i hi ↦ by
    have h := Finset.ext_iff.mp (filter_dyadicPt_lt_eq_range N u) i
    simp only [Finset.mem_filter, Finset.mem_range] at h
    exact ⟨fun h1 ↦ (h.mpr h1).2, fun h2 ↦ h.mp ⟨hi, h2⟩⟩
  have hK_ge : u ≤ dyadicPt N K := by
    unfold dyadicPt K; push_cast; rw [mul_div_cancel_right₀ _ (by positivity)]; exact huN
  have h_lower : u ≤ dyadicPt N p := by
    rcases eq_or_lt_of_le hp_le with hpK | hplt
    · rw [hpK]; exact hK_ge
    · by_contra! hlt
      exact (not_lt.mpr (le_refl p)) ((hmem_iff p hplt).mpr hlt)
  have h_upper : dyadicPt N p ≤ u + (2 : ℝ)⁻¹ ^ N := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · rw [hp0, dyadicPt_zero]; linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N)]
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
      rw [Nat.succ_eq_add_one] at hq
      have hp_le' : q + 1 ≤ K := by rw [← hq]; exact hp_le
      have hq_lt : dyadicPt N q < u :=
        (hmem_iff q (Nat.lt_of_succ_le hp_le')).mp (by rw [hq]; exact Nat.lt_succ_self q)
      have hstep : dyadicPt N (q + 1) = dyadicPt N q + (2 : ℝ)⁻¹ ^ N := by
        unfold dyadicPt; push_cast; rw [add_div, inv_pow, one_div]
      rw [hq, hstep]; linarith
  exact ⟨h_lower, h_upper⟩

lemma tendsto_dyadicGridApprox {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun N : ℕ ↦ dyadicGridApprox Ψ N u v) atTop (𝓝 (Ψ u v)) := by
  have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hu_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (dyadicIndex N u)) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hpow) ?_ ?_
    · filter_upwards [eventually_ge_atTop (Nat.ceil u)] with N hN
      have hceil : (⌈u⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hN.trans (Nat.le_add_right N 1)
      exact (dyadicPt_dyadicIndex_bounds hu ((Nat.le_ceil u).trans hceil)).1
    · filter_upwards [eventually_ge_atTop (Nat.ceil u)] with N hN
      have hceil : (⌈u⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hN.trans (Nat.le_add_right N 1)
      exact (dyadicPt_dyadicIndex_bounds hu ((Nat.le_ceil u).trans hceil)).2
  have hv_tend : Tendsto (fun N : ℕ ↦ dyadicPt N (dyadicIndex N v)) atTop (𝓝 v) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hpow) ?_ ?_
    · filter_upwards [eventually_ge_atTop (Nat.ceil v)] with N hN
      have hceil : (⌈v⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hN.trans (Nat.le_add_right N 1)
      exact (dyadicPt_dyadicIndex_bounds hv ((Nat.le_ceil v).trans hceil)).1
    · filter_upwards [eventually_ge_atTop (Nat.ceil v)] with N hN
      have hceil : (⌈v⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hN.trans (Nat.le_add_right N 1)
      exact (dyadicPt_dyadicIndex_bounds hv ((Nat.le_ceil v).trans hceil)).2
  have hpair : Tendsto
      (fun N : ℕ ↦ (dyadicPt N (dyadicIndex N u), dyadicPt N (dyadicIndex N v)))
      atTop (𝓝[(Ici 0 ×ˢ Ici 0)] (u, v)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hu_tend.prodMk_nhds hv_tend,
      .of_forall fun N ↦ ⟨dyadicPt_nonneg N _, dyadicPt_nonneg N _⟩⟩
  exact ((hcont (u, v) ⟨hu, hv⟩).tendsto.comp hpair).congr fun N ↦
    (dyadicGridApprox_eq Ψ hvan N u v).symm

end DyadicGridApproximation

section RieszSupermodularTheorem1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Double Lebesgue integral distributes over finite sums of jointly measurable nonnegative
functions. -/
theorem lintegral_lintegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → E → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable fun p : E × E ↦ f i p.1 p.2) :
    (∫⁻ x : E, ∫⁻ y : E, ∑ i ∈ s, f i x y) = ∑ i ∈ s, ∫⁻ x : E, ∫⁻ y : E, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_y : ∀ x : E, Measurable fun y : E ↦ f a x y := fun x ↦
      (hf a (Finset.mem_insert_self a s)).comp (measurable_const.prodMk measurable_id)
    have hinner : ∀ x : E,
        (∫⁻ y : E, f a x y + ∑ i ∈ s, f i x y) =
          (∫⁻ y : E, f a x y) + ∫⁻ y : E, ∑ i ∈ s, f i x y := fun x ↦
      lintegral_add_left (ha_y x) _
    rw [lintegral_congr hinner,
      lintegral_add_left (Measurable.lintegral_prod_right' (hf a (Finset.mem_insert_self a s))),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma ofReal_dyadicGridApprox_mul_eq {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) (N : ℕ) (u v : E → ℝ) (x y : E) :
    ENNReal.ofReal (dyadicGridApprox Ψ N (u x) (v y) * j ‖x - y‖) =
      ∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ m ∈ Finset.range ((N + 1) * 2 ^ N),
        ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
          (({z : E | dyadicPt N i < u z}).indicator (1 : E → ℝ≥0∞) x *
            ({z : E | dyadicPt N m < v z}).indicator 1 y *
            ENNReal.ofReal (j ‖x - y‖)) := by
  let K := (N + 1) * 2 ^ N
  have hsum_eq :
      dyadicGridApprox Ψ N (u x) (v y) * j ‖x - y‖ =
        ∑ i ∈ Finset.range K, ∑ m ∈ Finset.range K,
          dyadicRectDiff Ψ N i m *
            ({t : ℝ | dyadicPt N i < t}).indicator (1 : ℝ → ℝ) (u x) *
            ({t : ℝ | dyadicPt N m < t}).indicator (1 : ℝ → ℝ) (v y) * j ‖x - y‖ := by
    dsimp only [dyadicGridApprox, K]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hsum_eq]
  trans ∑ i ∈ Finset.range K, ENNReal.ofReal (∑ m ∈ Finset.range K,
      dyadicRectDiff Ψ N i m *
        ({t : ℝ | dyadicPt N i < t}).indicator (1 : ℝ → ℝ) (u x) *
        ({t : ℝ | dyadicPt N m < t}).indicator (1 : ℝ → ℝ) (v y) * j ‖x - y‖)
  · exact ofReal_finset_sum_of_nonneg (Finset.range K) fun i _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (dyadicRectDiff_nonneg hsup N i m)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (hj.1 _ (norm_nonneg _))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ m ∈ Finset.range K, ENNReal.ofReal (dyadicRectDiff Ψ N i m *
        ({t : ℝ | dyadicPt N i < t}).indicator (1 : ℝ → ℝ) (u x) *
        ({t : ℝ | dyadicPt N m < t}).indicator (1 : ℝ → ℝ) (v y) * j ‖x - y‖)
    · exact ofReal_finset_sum_of_nonneg (Finset.range K) fun m _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (dyadicRectDiff_nonneg hsup N i m)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (hj.1 _ (norm_nonneg _))
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hi : dyadicPt N i < u x <;> by_cases hm : dyadicPt N m < v y <;>
        simp only [mem_ofPred_eq, hi, hm, not_false_eq_true, indicator_of_mem, indicator_of_notMem,
          Pi.one_apply, mul_one, one_mul, mul_zero, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_mul (dyadicRectDiff_nonneg hsup N i m)]

private lemma rieszFunctional_dyadicGridApprox_eq {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) (hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖)
    (N : ℕ) {u v : E → ℝ} (hu_m : Measurable u) (hv_m : Measurable v) :
    rieszFunctional (dyadicGridApprox Ψ N) j u v =
      ∑ i ∈ Finset.range ((N + 1) * 2 ^ N), ∑ m ∈ Finset.range ((N + 1) * 2 ^ N),
        ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
          ∫⁻ x : E, ∫⁻ y : E,
            ({z : E | dyadicPt N i < u z}).indicator (1 : E → ℝ≥0∞) x *
            ({z : E | dyadicPt N m < v z}).indicator 1 y *
            ENNReal.ofReal (j ‖x - y‖) := by
  let K := (N + 1) * 2 ^ N
  have hbase_m : ∀ i m : ℕ, Measurable fun p : E × E ↦
      ({z : E | dyadicPt N i < u z}).indicator (1 : E → ℝ≥0∞) p.1 *
        ({z : E | dyadicPt N m < v z}).indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖) :=
    fun i m ↦
      (((measurable_const.indicator
          (measurableSet_lt measurable_const hu_m)).comp measurable_fst).mul
        ((measurable_const.indicator
          (measurableSet_lt measurable_const hv_m)).comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp hj_meas)
  have hterm_m : ∀ i m : ℕ, Measurable fun p : E × E ↦
      ENNReal.ofReal (dyadicRectDiff Ψ N i m) *
        (({z : E | dyadicPt N i < u z}).indicator (1 : E → ℝ≥0∞) p.1 *
          ({z : E | dyadicPt N m < v z}).indicator 1 p.2 * ENNReal.ofReal (j ‖p.1 - p.2‖)) :=
    fun i m ↦ measurable_const.mul (hbase_m i m)
  rw [rieszFunctional_def,
    lintegral_congr fun x ↦ lintegral_congr fun y ↦
      ofReal_dyadicGridApprox_mul_eq hsup hj N u v x y,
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

/-- Bounded compactly-supported case of `rieszFunctional_le_schwarzRearrangement`. -/
private lemma rieszFunctional_le_schwarzRearrangement_of_bdd_support {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {M R : ℝ} (hM : 0 ≤ M)
    (hj_bdd : ∀ r : ℝ, 0 ≤ r → j r ≤ M)
    {f g : E → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x : E, 0 ≤ f x) (hg_nn : ∀ y : E, 0 ≤ g y)
    (hf_bdd : ∀ x : E, f x ≤ M) (hg_bdd : ∀ y : E, g y ≤ M)
    (hf_supp : ∀ x : E, x ∉ Metric.ball (0 : E) R → f x = 0)
    (hg_supp : ∀ y : E, y ∉ Metric.ball (0 : E) R → g y = 0) :
    rieszFunctional Ψ j f g ≤ rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) := by
  have hj_anti : Antitone fun t : ℝ ↦ j (max t 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
    have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
      funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
    rw [this]
    exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm
  have h_grid_le : ∀ N : ℕ,
      rieszFunctional (dyadicGridApprox Ψ N) j f g ≤
        rieszFunctional (dyadicGridApprox Ψ N) j (schwarzSymm f) (schwarzSymm g) := by
    intro N
    rw [rieszFunctional_dyadicGridApprox_eq hsup hj hj_meas N hf_meas hg_meas,
      rieszFunctional_dyadicGridApprox_eq hsup hj hj_meas N
        (measurable_schwarzSymm f) (measurable_schwarzSymm g)]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    refine mul_le_mul_right ?_ _
    rw [setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd hf_nn hf_bdd (dyadicPt_nonneg N i),
      setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd hg_nn hg_bdd (dyadicPt_nonneg N m)]
    exact lintegral_indicator_riesz_kernel_le
      (measurableSet_lt measurable_const hf_meas) (measurableSet_lt measurable_const hg_meas) hj
  have hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) := by
    have hcont_all : Continuous fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
      hcont.comp_continuous ((continuous_fst.max continuous_const).prodMk
        (continuous_snd.max continuous_const)) fun p ↦ ⟨le_max_right _ _, le_max_right _ _⟩
    exact hcont_all.measurable
  have h_prod : ∀ (u v : E → ℝ), Measurable u → Measurable v →
      (∀ x : E, 0 ≤ u x) → (∀ y : E, 0 ≤ v y) →
      rieszFunctional Ψ j u v =
        ∫⁻ p : E × E, ENNReal.ofReal (Ψ (u p.1) (v p.2) * j ‖p.1 - p.2‖) := by
    intro u v hu_m hv_m hu_nn hv_nn
    have hm : Measurable fun p : E × E ↦ ENNReal.ofReal (Ψ (u p.1) (v p.2) * j ‖p.1 - p.2‖) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hj_meas)
      convert hΨ_meas.comp ((hu_m.comp measurable_fst).prodMk (hv_m.comp measurable_snd)) using 1
      ext p; simp [max_eq_left (hu_nn p.1), max_eq_left (hv_nn p.2)]
    exact (lintegral_prod _ hm.aemeasurable).symm
  have h_grid_prod : ∀ (N : ℕ) (u v : E → ℝ), Measurable u → Measurable v →
      rieszFunctional (dyadicGridApprox Ψ N) j u v =
        ∫⁻ p : E × E,
          ENNReal.ofReal (dyadicGridApprox Ψ N (u p.1) (v p.2) * j ‖p.1 - p.2‖) := by
    intro N u v hu_m hv_m
    have hm_grid : Measurable fun p : E × E ↦ dyadicGridApprox Ψ N (u p.1) (v p.2) := by
      unfold dyadicGridApprox
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
      exact (measurable_const.mul
        ((measurable_const.indicator
          (measurableSet_lt measurable_const hu_m)).comp measurable_fst)).mul
        ((measurable_const.indicator
          (measurableSet_lt measurable_const hv_m)).comp measurable_snd)
    exact (lintegral_prod _
      (ENNReal.measurable_ofReal.comp (hm_grid.mul hj_meas)).aemeasurable).symm
  rw [h_prod f g hf_meas hg_meas hf_nn hg_nn,
    h_prod (schwarzSymm f) (schwarzSymm g)
      (measurable_schwarzSymm f) (measurable_schwarzSymm g)
      (schwarzSymm_nonneg f) (schwarzSymm_nonneg g)]
  have hf_star_supp : ∀ x : E, x ∉ Metric.ball (0 : E) R → schwarzSymm f x = 0 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hnot_mem : x ∉ {y : E | (0 : ℝ) < schwarzSymm f y} := by
      rw [setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd hf_nn hf_bdd le_rfl,
        mem_symmetrizedBall_iff, not_lt]
      refine (measure_mono (fun y hy ↦ ?_)).trans (measure_mono (Metric.ball_subset_ball hx))
      by_contra hnot
      rw [Set.mem_ofPred_eq, hf_supp y hnot] at hy
      exact lt_irrefl 0 hy
    simp only [mem_ofPred_eq, not_lt] at hnot_mem
    exact le_antisymm hnot_mem (schwarzSymm_nonneg f x)
  have hg_star_supp : ∀ y : E, y ∉ Metric.ball (0 : E) R → schwarzSymm g y = 0 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
    have hnot_mem : y ∉ {z : E | (0 : ℝ) < schwarzSymm g z} := by
      rw [setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd hg_nn hg_bdd le_rfl,
        mem_symmetrizedBall_iff, not_lt]
      refine (measure_mono (fun z hz ↦ ?_)).trans (measure_mono (Metric.ball_subset_ball hy))
      by_contra hnot
      rw [Set.mem_ofPred_eq, hg_supp z hnot] at hz
      exact lt_irrefl 0 hz
    simp only [mem_ofPred_eq, not_lt] at hnot_mem
    exact le_antisymm hnot_mem (schwarzSymm_nonneg g y)
  have hf_star_bdd : ∀ x : E, schwarzSymm f x ≤ M := fun x ↦ by
    rw [schwarzSymm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (schwarzRearrangement_ofReal_le_of_le_const hf_bdd x)).trans_eq (ENNReal.toReal_ofReal hM)
  have hg_star_bdd : ∀ y : E, schwarzSymm g y ≤ M := fun y ↦ by
    rw [schwarzSymm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (schwarzRearrangement_ofReal_le_of_le_const hg_bdd y)).trans_eq (ENNReal.toReal_ofReal hM)
  let dom : E × E → ℝ≥0∞ :=
    (Metric.ball (0 : E) R ×ˢ Metric.ball (0 : E) R).indicator
      (fun _ ↦ ENNReal.ofReal (Ψ (M + 1) (M + 1) * M))
  have hdom_fin : (∫⁻ p : E × E, dom p) ≠ ⊤ := by
    rw [lintegral_indicator (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet),
      setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne)
  have hdom_bound : ∀ N : ℕ, ∀ p : E × E,
      ENNReal.ofReal (dyadicGridApprox Ψ N (schwarzSymm f p.1) (schwarzSymm g p.2) *
        j ‖p.1 - p.2‖) ≤ dom p := by
    intro N p
    by_cases hp : p ∈ Metric.ball (0 : E) R ×ˢ Metric.ball (0 : E) R
    · simp only [dom, hp, indicator_of_mem]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dyadicGridApprox_eq Ψ hvan N]
      have h_pt_le : ∀ {u : ℝ}, 0 ≤ u → u ≤ M → dyadicPt N (dyadicIndex N u) ≤ M + 1 :=
        fun {u} hu0 huM ↦ by
          rcases le_or_gt u (N + 1) with hleN | _
          · exact (dyadicPt_dyadicIndex_bounds hu0 hleN).2.trans
              (by linarith [pow_le_one₀ (by norm_num) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := N)])
          · have hp_le : dyadicIndex N u ≤ (N + 1) * 2 ^ N := by
              simpa [dyadicIndex] using
                Finset.card_filter_le (Finset.range ((N + 1) * 2 ^ N)) (fun i ↦ dyadicPt N i < u)
            have hle1 : dyadicPt N (dyadicIndex N u) ≤ N + 1 := by
              calc dyadicPt N (dyadicIndex N u)
                  ≤ dyadicPt N ((N + 1) * 2 ^ N) := by
                    rcases eq_or_lt_of_le hp_le with heq | hlt
                    · rw [heq]
                    · exact (dyadicPt_strictMono N hlt).le
                _ = N + 1 := by
                    unfold dyadicPt; push_cast; rw [mul_div_cancel_right₀ _ (by positivity)]
            linarith
      have hΨ_le : Ψ (dyadicPt N (dyadicIndex N (schwarzSymm f p.1)))
          (dyadicPt N (dyadicIndex N (schwarzSymm g p.2))) ≤ Ψ (M + 1) (M + 1) :=
        (hsup.mono_left hvan (dyadicPt_nonneg N _)
          (h_pt_le (schwarzSymm_nonneg f p.1) (hf_star_bdd p.1)) (dyadicPt_nonneg N _)).trans
          (hsup.mono_right hvan (by linarith) (dyadicPt_nonneg N _)
            (h_pt_le (schwarzSymm_nonneg g p.2) (hg_star_bdd p.2)))
      exact mul_le_mul hΨ_le (hj_bdd _ (norm_nonneg _)) (hj.1 _ (norm_nonneg _))
        (hsup.nonneg hvan (by linarith) (by linarith))
    · simp only [dom, hp, not_false_eq_true, indicator_of_notMem, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero]
      rw [mem_prod, not_and_or] at hp
      rw [dyadicGridApprox_eq Ψ hvan N]
      have hidx0 : dyadicIndex N 0 = 0 := by simp [dyadicIndex, dyadicPt_nonneg]
      rcases hp with hp1 | hp2
      · rw [hf_star_supp p.1 hp1, hidx0, dyadicPt_zero, hvan.2 _ (dyadicPt_nonneg N _), zero_mul]
      · rw [hg_star_supp p.2 hp2, hidx0, dyadicPt_zero, hvan.1 _ (dyadicPt_nonneg N _), zero_mul]
  have hrhs_tend : Tendsto
      (fun N : ℕ ↦ ∫⁻ p : E × E,
        ENNReal.ofReal (dyadicGridApprox Ψ N (schwarzSymm f p.1) (schwarzSymm g p.2) *
          j ‖p.1 - p.2‖))
      atTop (𝓝 (∫⁻ p : E × E,
        ENNReal.ofReal (Ψ (schwarzSymm f p.1) (schwarzSymm g p.2) * j ‖p.1 - p.2‖))) := by
    refine tendsto_lintegral_of_dominated_convergence dom ?_
      (fun N ↦ .of_forall (hdom_bound N)) hdom_fin (.of_forall fun p ↦ ?_)
    · intro N
      have hm_grid : Measurable fun p : E × E ↦
          dyadicGridApprox Ψ N (schwarzSymm f p.1) (schwarzSymm g p.2) := by
        unfold dyadicGridApprox
        refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
        exact (measurable_const.mul
          ((measurable_const.indicator
            (measurableSet_lt measurable_const (measurable_schwarzSymm f))).comp
            measurable_fst)).mul
          ((measurable_const.indicator
            (measurableSet_lt measurable_const (measurable_schwarzSymm g))).comp measurable_snd)
      exact ENNReal.measurable_ofReal.comp (hm_grid.mul hj_meas)
    · exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_dyadicGridApprox hcont hvan (schwarzSymm_nonneg f p.1)
          (schwarzSymm_nonneg g p.2)).mul_const _)
  have hlhs_le : (∫⁻ p : E × E, ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖)) ≤
      Filter.liminf
        (fun N : ℕ ↦ ∫⁻ p : E × E,
          ENNReal.ofReal (dyadicGridApprox Ψ N (f p.1) (g p.2) * j ‖p.1 - p.2‖))
        atTop := by
    have hpt_lim : ∀ p : E × E,
        ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) =
          Filter.liminf
            (fun N : ℕ ↦ ENNReal.ofReal (dyadicGridApprox Ψ N (f p.1) (g p.2) * j ‖p.1 - p.2‖))
            atTop := fun p ↦
      (((ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_dyadicGridApprox hcont hvan (hf_nn p.1) (hg_nn p.2)).mul_const _)).liminf_eq).symm
    simp_rw [hpt_lim]
    refine lintegral_liminf_le' fun N ↦ ?_
    have hm_grid : Measurable fun p : E × E ↦ dyadicGridApprox Ψ N (f p.1) (g p.2) := by
      unfold dyadicGridApprox
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
      exact (measurable_const.mul
        ((measurable_const.indicator
          (measurableSet_lt measurable_const hf_meas)).comp measurable_fst)).mul
        ((measurable_const.indicator
          (measurableSet_lt measurable_const hg_meas)).comp measurable_snd)
    exact (ENNReal.measurable_ofReal.comp (hm_grid.mul hj_meas)).aemeasurable
  refine hlhs_le.trans ?_
  have hlim_le : Filter.liminf
      (fun N : ℕ ↦ ∫⁻ p : E × E,
        ENNReal.ofReal (dyadicGridApprox Ψ N (f p.1) (g p.2) * j ‖p.1 - p.2‖))
      atTop ≤
      Filter.liminf
        (fun N : ℕ ↦ ∫⁻ p : E × E,
          ENNReal.ofReal (dyadicGridApprox Ψ N (schwarzSymm f p.1) (schwarzSymm g p.2) *
            j ‖p.1 - p.2‖))
        atTop := by
    refine Filter.liminf_le_liminf (.of_forall fun N ↦ ?_)
    rw [← h_grid_prod N f g hf_meas hg_meas,
      ← h_grid_prod N (schwarzSymm f) (schwarzSymm g)
        (measurable_schwarzSymm f) (measurable_schwarzSymm g)]
    exact h_grid_le N
  exact hlim_le.trans_eq hrhs_tend.liminf_eq

/-- **Supermodular Riesz rearrangement inequality (`[c4, Theorem 1]`, eq. (3.3))**:
for any jointly continuous supermodular integrand `Ψ` on `[0, ∞) × [0, ∞)` vanishing at
hyperplanes, any Riesz kernel `j`, and any nonnegative measurable functions `f, g : E → ℝ`
vanishing at infinity (`VanishesAtInfinity`),
$$J(f, g) \le J(f^*, g^*).$$ -/
theorem rieszFunctional_le_schwarzRearrangement {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f g : E → ℝ}
    (hf : VanishesAtInfinity f) (hg : VanishesAtInfinity g) :
    rieszFunctional Ψ j f g ≤ rieszFunctional Ψ j (schwarzSymm f) (schwarzSymm g) := by
  let f_n : ℕ → E → ℝ := fun n x ↦
    (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (fun z ↦ min (f z) (n + 1 : ℝ)) x
  let g_n : ℕ → E → ℝ := fun n y ↦
    (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (fun z ↦ min (g z) (n + 1 : ℝ)) y
  let j_n : ℕ → ℝ → ℝ := fun n r ↦ min (j r) (n + 1 : ℝ)
  have hf_n_mono : Monotone f_n := fun m n hmn x ↦ by
    dsimp only [f_n]
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    by_cases hx : x ∈ Metric.ball (0 : E) (m + 1 : ℝ)
    · have hx' : x ∈ Metric.ball (0 : E) (n + 1 : ℝ) := Metric.ball_subset_ball hmn' hx
      simp only [hx, hx', indicator_of_mem]
      exact min_le_min le_rfl hmn'
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      exact Set.indicator_nonneg (fun z _ ↦ le_min (hf.2.1 z) (by positivity)) x
  have hg_n_mono : Monotone g_n := fun m n hmn y ↦ by
    dsimp only [g_n]
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    by_cases hy : y ∈ Metric.ball (0 : E) (m + 1 : ℝ)
    · have hy' : y ∈ Metric.ball (0 : E) (n + 1 : ℝ) := Metric.ball_subset_ball hmn' hy
      simp only [hy, hy', indicator_of_mem]
      exact min_le_min le_rfl hmn'
    · simp only [hy, not_false_eq_true, indicator_of_notMem]
      exact Set.indicator_nonneg (fun z _ ↦ le_min (hg.2.1 z) (by positivity)) y
  have hj_n_mono : Monotone j_n := fun m n hmn r ↦
    min_le_min le_rfl (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have h_sup_fn : ∀ x : E, (⨆ n : ℕ, f_n n x) = f x := fun x ↦ by
    have hbdd : BddAbove (range fun n : ℕ ↦ f_n n x) := by
      refine ⟨f x, Set.forall_mem_range.2 fun n ↦ ?_⟩
      by_cases hx : x ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · simp [f_n, hx]
      · simp [f_n, hx, hf.2.1 x]
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · by_cases hx : x ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · simp [f_n, hx]
      · simp [f_n, hx, hf.2.1 x]
    · obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ (f x))
      have hx_mem : x ∈ Metric.ball (0 : E) (N + 1 : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖x‖ (f x)]
      calc f x = f_n N x := by
            simp [f_n, hx_mem, min_eq_left (by linarith [le_max_right ‖x‖ (f x)] : f x ≤ N + 1)]
        _ ≤ ⨆ n : ℕ, f_n n x := le_ciSup hbdd N
  have h_sup_gn : ∀ y : E, (⨆ n : ℕ, g_n n y) = g y := fun y ↦ by
    have hbdd : BddAbove (range fun n : ℕ ↦ g_n n y) := by
      refine ⟨g y, Set.forall_mem_range.2 fun n ↦ ?_⟩
      by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · simp [g_n, hy]
      · simp [g_n, hy, hg.2.1 y]
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · simp [g_n, hy]
      · simp [g_n, hy, hg.2.1 y]
    · obtain ⟨N, hN⟩ := exists_nat_gt (max ‖y‖ (g y))
      have hy_mem : y ∈ Metric.ball (0 : E) (N + 1 : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖y‖ (g y)]
      calc g y = g_n N y := by
            simp [g_n, hy_mem, min_eq_left (by linarith [le_max_right ‖y‖ (g y)] : g y ≤ N + 1)]
        _ ≤ ⨆ n : ℕ, g_n n y := le_ciSup hbdd N
  have h_sup_jn : ∀ {r : ℝ}, 0 ≤ r → (⨆ n : ℕ, j_n n r) = j r := fun {r} _ ↦ by
    have hbdd : BddAbove (range fun n : ℕ ↦ j_n n r) :=
      ⟨j r, Set.forall_mem_range.2 fun _ ↦ min_le_left _ _⟩
    refine le_antisymm (ciSup_le fun _ ↦ min_le_left _ _) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (j r)
    calc j r = j_n N r := by simp [j_n, min_eq_left (by linarith : j r ≤ N + 1)]
      _ ≤ ⨆ n : ℕ, j_n n r := le_ciSup hbdd N
  have h_schwarz_sup : ∀ (u : E → ℝ) (u_n : ℕ → E → ℝ),
      (∀ x : E, 0 ≤ u x) → (∀ n x, 0 ≤ u_n n x) → (∀ n x, u_n n x ≤ u x) → Monotone u_n →
      (∀ x : E, (⨆ n : ℕ, u_n n x) = u x) →
      ∀ x : E,
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x ≠ ⊤ →
        (⨆ n : ℕ, schwarzSymm (u_n n) x) = schwarzSymm u x := by
    intro u u_n hu_nn hun_nn hun_le hun_mono hun_sup x hfin
    have hrearr_mono : Monotone fun n : ℕ ↦
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u_n n z)) x :=
      fun m n hmn ↦ TauCeti.schwarzRearrangement_mono volume
        (fun z ↦ ENNReal.ofReal_le_ofReal (hun_mono hmn z)) x
    have hrearr_sup : (⨆ n : ℕ,
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u_n n z)) x) =
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x := by
      refine eq_of_forall_lt_iff fun t ↦ ?_
      rw [lt_iSup_iff, TauCeti.lt_schwarzRearrangement_iff]
      simp_rw [TauCeti.lt_schwarzRearrangement_iff]
      have hunion : {z : E | t < ENNReal.ofReal (u z)} =
          ⋃ n : ℕ, {z : E | t < ENNReal.ofReal (u_n n z)} := by
        ext z
        simp only [mem_ofPred_eq, mem_iUnion]
        have hbdd_z : BddAbove (range fun n : ℕ ↦ u_n n z) :=
          ⟨u z, Set.forall_mem_range.2 fun n ↦ hun_le n z⟩
        constructor
        · intro ht
          have ht_ne : t ≠ ⊤ := (ht.trans_le le_top).ne
          have ht_real : t.toReal < u z := by
            have h1 : ENNReal.ofReal t.toReal < ENNReal.ofReal (u z) := by
              rwa [ENNReal.ofReal_toReal ht_ne]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp h1
          rw [← hun_sup z, lt_ciSup_iff hbdd_z] at ht_real
          obtain ⟨n, hn⟩ := ht_real
          refine ⟨n, ?_⟩
          rw [← ENNReal.ofReal_toReal ht_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hn
        · rintro ⟨n, hn⟩
          exact hn.trans_le (ENNReal.ofReal_le_ofReal (hun_le n z))
      have hset_mono : Monotone fun n : ℕ ↦ {z : E | t < ENNReal.ofReal (u_n n z)} :=
        fun m n hmn z hz ↦ hz.trans_le (ENNReal.ofReal_le_ofReal (hun_mono hmn z))
      rw [hunion, hset_mono.measure_iUnion, lt_iSup_iff]
    simp only [schwarzSymm_def, ← hrearr_sup]
    have h_ne_top : ∀ n : ℕ,
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u_n n z)) x ≠ ⊤ :=
      fun n ↦ ((le_iSup _ n).trans_lt (lt_top_iff_ne_top.mpr (hrearr_sup ▸ hfin))).ne
    exact (ENNReal.toReal_iSup h_ne_top).symm
  have hj_anti : Antitone fun t : ℝ ↦ j (max t 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) := by
    have hcont_all : Continuous fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
      hcont.comp_continuous ((continuous_fst.max continuous_const).prodMk
        (continuous_snd.max continuous_const)) fun p ↦ ⟨le_max_right _ _, le_max_right _ _⟩
    exact hcont_all.measurable
  have h_mct_side : ∀ (u : E → ℝ) (u_n : ℕ → E → ℝ) (v : E → ℝ) (v_n : ℕ → E → ℝ),
      Measurable u → (∀ n, Measurable (u_n n)) → (∀ x, 0 ≤ u x) → (∀ n x, 0 ≤ u_n n x) →
      (∀ᵐ x ∂volume, ∀ n, u_n n x ≤ u x) → Monotone u_n → (∀ᵐ x ∂volume, (⨆ n, u_n n x) = u x) →
      Measurable v → (∀ n, Measurable (v_n n)) → (∀ y, 0 ≤ v y) → (∀ n y, 0 ≤ v_n n y) →
      (∀ᵐ y ∂volume, ∀ n, v_n n y ≤ v y) → Monotone v_n → (∀ᵐ y ∂volume, (⨆ n, v_n n y) = v y) →
      (⨆ n : ℕ, rieszFunctional Ψ (j_n n) (u_n n) (v_n n)) = rieszFunctional Ψ j u v := by
    intro u u_n v v_n hu hu_n hu_nn hun_nn hun_le hun_m hun_sup
      hv hv_n hv_nn hvn_nn hvn_le hvn_m hvn_sup
    have hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
      have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
        funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
      rw [this]
      exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm
    have hjn_meas : ∀ n : ℕ, Measurable fun p : E × E ↦ j_n n ‖p.1 - p.2‖ := fun n ↦
      hj_meas.min measurable_const
    have hm_n : ∀ n : ℕ, Measurable fun p : E × E ↦
        ENNReal.ofReal (Ψ (u_n n p.1) (v_n n p.2) * j_n n ‖p.1 - p.2‖) := fun n ↦ by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ (hjn_meas n))
      convert hΨ_meas.comp (((hu_n n).comp measurable_fst).prodMk ((hv_n n).comp measurable_snd))
        using 1
      ext p; simp [max_eq_left (hun_nn n p.1), max_eq_left (hvn_nn n p.2)]
    have h_to_prod : ∀ (n : ℕ),
        rieszFunctional Ψ (j_n n) (u_n n) (v_n n) =
          ∫⁻ p : E × E, ENNReal.ofReal (Ψ (u_n n p.1) (v_n n p.2) * j_n n ‖p.1 - p.2‖) :=
      fun n ↦ (lintegral_prod _ (hm_n n).aemeasurable).symm
    have h_to_prod_lim : rieszFunctional Ψ j u v =
        ∫⁻ p : E × E, ENNReal.ofReal (Ψ (u p.1) (v p.2) * j ‖p.1 - p.2‖) := by
      have hm : Measurable fun p : E × E ↦ ENNReal.ofReal (Ψ (u p.1) (v p.2) * j ‖p.1 - p.2‖) := by
        refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hj_meas)
        convert hΨ_meas.comp ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd)) using 1
        ext p; simp [max_eq_left (hu_nn p.1), max_eq_left (hv_nn p.2)]
      exact (lintegral_prod _ hm.aemeasurable).symm
    simp_rw [h_to_prod]
    rw [h_to_prod_lim]
    have hseq_mono : Monotone fun n : ℕ ↦ fun p : E × E ↦
        ENNReal.ofReal (Ψ (u_n n p.1) (v_n n p.2) * j_n n ‖p.1 - p.2‖) := by
      intro m n hmn p
      refine ENNReal.ofReal_le_ofReal ?_
      have hΨ_le : Ψ (u_n m p.1) (v_n m p.2) ≤ Ψ (u_n n p.1) (v_n n p.2) :=
        (hsup.mono_left hvan (hun_nn m p.1) (hun_m hmn p.1) (hvn_nn m p.2)).trans
          (hsup.mono_right hvan (hun_nn n p.1) (hvn_nn m p.2) (hvn_m hmn p.2))
      exact mul_le_mul hΨ_le (hj_n_mono hmn _)
        (le_min (hj.1 ‖p.1 - p.2‖ (norm_nonneg (p.1 - p.2))) (by positivity))
        (hsup.nonneg hvan (hun_nn n p.1) (hvn_nn n p.2))
    rw [← lintegral_iSup hm_n hseq_mono]
    refine lintegral_congr_ae ?_
    have hp1_ae : ∀ᵐ p : E × E ∂volume.prod volume, (⨆ n, u_n n p.1) = u p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hun_sup
    have hp2_ae : ∀ᵐ p : E × E ∂volume.prod volume, (⨆ n, v_n n p.2) = v p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hvn_sup
    have hp1_le : ∀ᵐ p : E × E ∂volume.prod volume, ∀ n, u_n n p.1 ≤ u p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hun_le
    have hp2_le : ∀ᵐ p : E × E ∂volume.prod volume, ∀ n, v_n n p.2 ≤ v p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hvn_le
    filter_upwards [hp1_ae, hp2_ae, hp1_le, hp2_le] with p hp1 hp2 hle1 hle2
    have htend_u : Tendsto (fun n : ℕ ↦ u_n n p.1) atTop (𝓝 (u p.1)) :=
      hp1 ▸ tendsto_atTop_ciSup (fun m n hmn ↦ hun_m hmn p.1)
        ⟨u p.1, Set.forall_mem_range.2 fun n ↦ hle1 n⟩
    have htend_v : Tendsto (fun n : ℕ ↦ v_n n p.2) atTop (𝓝 (v p.2)) :=
      hp2 ▸ tendsto_atTop_ciSup (fun m n hmn ↦ hvn_m hmn p.2)
        ⟨v p.2, Set.forall_mem_range.2 fun n ↦ hle2 n⟩
    have htend_j : Tendsto (fun n : ℕ ↦ j_n n ‖p.1 - p.2‖) atTop (𝓝 (j ‖p.1 - p.2‖)) :=
      (h_sup_jn (norm_nonneg (p.1 - p.2))) ▸
        tendsto_atTop_ciSup (fun m n hmn ↦ hj_n_mono hmn ‖p.1 - p.2‖)
          ⟨j ‖p.1 - p.2‖, Set.forall_mem_range.2 fun _ ↦ min_le_left _ _⟩
    have hpair : Tendsto (fun n : ℕ ↦ (u_n n p.1, v_n n p.2)) atTop
        (𝓝[(Ici 0 ×ˢ Ici 0)] (u p.1, v p.2)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨htend_u.prodMk_nhds htend_v, .of_forall fun n ↦ ⟨hun_nn n p.1, hvn_nn n p.2⟩⟩
    have hΨ_tend : Tendsto (fun n : ℕ ↦ Ψ (u_n n p.1) (v_n n p.2)) atTop (𝓝 (Ψ (u p.1) (v p.2))) :=
      (hcont (u p.1, v p.2) ⟨hu_nn p.1, hv_nn p.2⟩).tendsto.comp hpair
    have hprod_tend :
        Tendsto (fun n : ℕ ↦ Ψ (u_n n p.1) (v_n n p.2) * j_n n ‖p.1 - p.2‖) atTop
          (𝓝 (Ψ (u p.1) (v p.2) * j ‖p.1 - p.2‖)) := hΨ_tend.mul htend_j
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hseq_mono hmn p)
      ((ENNReal.continuous_ofReal.tendsto _).comp hprod_tend)
  have h_ae_fin : ∀ (u : E → ℝ), VanishesAtInfinity u →
      ∀ᵐ x ∂volume,
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x ≠ ⊤ := by
    intro u hu
    by_cases hsub : Subsingleton E
    · filter_upwards with x
      rw [Subsingleton.elim x 0]
      exact ((schwarzRearrangement_ofReal_le_of_le_const (k := u 0)
        (fun z ↦ by rw [Subsingleton.elim z 0]) 0).trans_lt ENNReal.ofReal_lt_top).ne
    · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
      have h0 : ({0} : Set E)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : E)
      filter_upwards [h0] with x hx
      exact hu.schwarzRearrangement_ne_top hx
  have hf_n_le : ∀ (n : ℕ) (x : E), f_n n x ≤ f x := fun n x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E) (n + 1 : ℝ)
    · simp [f_n, hx]
    · simp [f_n, hx, hf.2.1 x]
  have hg_n_le : ∀ (n : ℕ) (y : E), g_n n y ≤ g y := fun n y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
    · simp [g_n, hy]
    · simp [g_n, hy, hg.2.1 y]
  have hf_star_sup : ∀ᵐ x ∂volume, (⨆ n : ℕ, schwarzSymm (f_n n) x) = schwarzSymm f x := by
    filter_upwards [h_ae_fin f hf] with x hfin
    exact h_schwarz_sup f f_n hf.2.1
      (fun n z ↦ Set.indicator_nonneg (fun w _ ↦ le_min (hf.2.1 w) (by positivity)) z)
      hf_n_le hf_n_mono h_sup_fn x hfin
  have hg_star_sup : ∀ᵐ y ∂volume, (⨆ n : ℕ, schwarzSymm (g_n n) y) = schwarzSymm g y := by
    filter_upwards [h_ae_fin g hg] with y hfin
    exact h_schwarz_sup g g_n hg.2.1
      (fun n z ↦ Set.indicator_nonneg (fun w _ ↦ le_min (hg.2.1 w) (by positivity)) z)
      hg_n_le hg_n_mono h_sup_gn y hfin
  have hf_star_le : ∀ᵐ x ∂volume, ∀ n : ℕ, schwarzSymm (f_n n) x ≤ schwarzSymm f x := by
    filter_upwards [h_ae_fin f hf] with x hfin n
    exact ENNReal.toReal_mono hfin
      (TauCeti.schwarzRearrangement_mono volume
        (fun z ↦ ENNReal.ofReal_le_ofReal (hf_n_le n z)) x)
  have hg_star_le : ∀ᵐ y ∂volume, ∀ n : ℕ, schwarzSymm (g_n n) y ≤ schwarzSymm g y := by
    filter_upwards [h_ae_fin g hg] with y hfin n
    exact ENNReal.toReal_mono hfin
      (TauCeti.schwarzRearrangement_mono volume
        (fun z ↦ ENNReal.ofReal_le_ofReal (hg_n_le n z)) y)
  rw [← h_mct_side f f_n g g_n hf.1
      (fun n ↦ (hf.1.min measurable_const).indicator isOpen_ball.measurableSet)
      hf.2.1 (fun n x ↦ Set.indicator_nonneg (fun z _ ↦ le_min (hf.2.1 z) (by positivity)) x)
      (.of_forall fun x n ↦ hf_n_le n x) hf_n_mono (.of_forall h_sup_fn)
      hg.1 (fun n ↦ (hg.1.min measurable_const).indicator isOpen_ball.measurableSet)
      hg.2.1 (fun n y ↦ Set.indicator_nonneg (fun z _ ↦ le_min (hg.2.1 z) (by positivity)) y)
      (.of_forall fun y n ↦ hg_n_le n y) hg_n_mono (.of_forall h_sup_gn),
    ← h_mct_side (schwarzSymm f) (fun n ↦ schwarzSymm (f_n n))
      (schwarzSymm g) (fun n ↦ schwarzSymm (g_n n))
      (measurable_schwarzSymm f) (fun n ↦ measurable_schwarzSymm (f_n n))
      (schwarzSymm_nonneg f) (fun n x ↦ schwarzSymm_nonneg (f_n n) x)
      hf_star_le
      (fun m n hmn x ↦ ENNReal.toReal_mono
        ((schwarzRearrangement_ofReal_le_of_le_const (k := (n + 1 : ℝ)) (fun z ↦ by
          by_cases hz : z ∈ Metric.ball (0 : E) (n + 1 : ℝ)
          · simp [f_n, hz]
          · dsimp only [f_n]; rw [indicator_of_notMem hz]; positivity) x).trans_lt
            ENNReal.ofReal_lt_top).ne
        (TauCeti.schwarzRearrangement_mono volume
          (fun z ↦ ENNReal.ofReal_le_ofReal (hf_n_mono hmn z)) x))
      hf_star_sup
      (measurable_schwarzSymm g) (fun n ↦ measurable_schwarzSymm (g_n n))
      (schwarzSymm_nonneg g) (fun n y ↦ schwarzSymm_nonneg (g_n n) y)
      hg_star_le
      (fun m n hmn y ↦ ENNReal.toReal_mono
        ((schwarzRearrangement_ofReal_le_of_le_const (k := (n + 1 : ℝ)) (fun z ↦ by
          by_cases hz : z ∈ Metric.ball (0 : E) (n + 1 : ℝ)
          · simp [g_n, hz]
          · dsimp only [g_n]; rw [indicator_of_notMem hz]; positivity) y).trans_lt
            ENNReal.ofReal_lt_top).ne
        (TauCeti.schwarzRearrangement_mono volume
          (fun z ↦ ENNReal.ofReal_le_ofReal (hg_n_mono hmn z)) y))
      hg_star_sup]
  refine iSup_mono fun n ↦ ?_
  refine rieszFunctional_le_schwarzRearrangement_of_bdd_support hcont hvan hsup
    ⟨fun r hr ↦ le_min (hj.1 r hr) (by positivity),
      fun a ha b hb hab ↦ min_le_min (hj.2 ha hb hab) le_rfl⟩
    (by positivity) (fun _ _ ↦ min_le_right _ _)
    ((hf.1.min measurable_const).indicator isOpen_ball.measurableSet)
    ((hg.1.min measurable_const).indicator isOpen_ball.measurableSet)
    (fun x ↦ Set.indicator_nonneg (fun z _ ↦ le_min (hf.2.1 z) (by positivity)) x)
    (fun y ↦ Set.indicator_nonneg (fun z _ ↦ le_min (hg.2.1 z) (by positivity)) y)
    (fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · simp [f_n, hx]
      · dsimp only [f_n]; rw [indicator_of_notMem hx]; positivity)
    (fun y ↦ by
      by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · simp [g_n, hy]
      · dsimp only [g_n]; rw [indicator_of_notMem hy]; positivity)
    (fun x hx ↦ by dsimp only [f_n]; rw [indicator_of_notMem hx])
    (fun y hy ↦ by dsimp only [g_n]; rw [indicator_of_notMem hy])

end RieszSupermodularTheorem1

end Papers.arxiv_0903_2821
