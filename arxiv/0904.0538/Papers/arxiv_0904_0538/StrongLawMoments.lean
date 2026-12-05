module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_0904_0538.CesaroWeights
public import Papers.arxiv_0904_0538.Symmetrization

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Papers.arxiv_0904_0538.MultiIndexMoments

/-!
# Moment and Tail-Series Characterization for the Two-Parameter Cesàro Strong Law

Formalization of the strong-law moment condition `HasStrongLawMoment2D`, its algebraic and
symmetrization invariance properties, the two-parameter hyperbolic tail-series equivalence, and
the decreasing truncation array supporting Section 5 ("Almost sure convergence") of Allan Gut and
Ulrich Stadtmüller, *Cesàro summation for random fields* (`arXiv:0904.0538v1`), proved under
standard Lean axioms:

- **Moment condition (`HasStrongLawMoment2D`)**: $\mathbb{E}|X_0|^{1/\alpha} < \infty$
  ($\alpha < \beta$) and $\mathbb{E}[|X_0|^{1/\alpha} \log^+ |X_0|] < \infty$ ($\alpha = \beta$),
  with scaling, centering, lower-moment integrability, and symmetrization equivalences.
- **Two-parameter tail series (`summable_tail_rpow_2D_iff_hasStrongLawMoment2D`)**:
  equivalence between `HasStrongLawMoment2D α β P X₀` and
  $\sum_{k,l \ge 0} P(|X_0| > c (k + 1)^\alpha (l + 1)^\beta) < \infty$ for $0 < \alpha \le \beta$
  and $c > 0$.
- **Antitone truncation array (`exists_antitone_eta_summable_2D`)**: construction of a vanishing
  coordinatewise nonincreasing array $\eta(q) \in (0, 1)$ preserving tail-probability summability.

## Main declarations

* `Papers.«arxiv-0904.0538».HasStrongLawMoment2D`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_def`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_iff`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_of_lt`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_of_eq`,
  `Papers.«arxiv-0904.0538».integrable_rpow_of_hasStrongLawMoment2D`,
  `Papers.«arxiv-0904.0538».integrable_of_hasStrongLawMoment2D`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_const_mul_iff`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_sub_const_iff`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_congr_identDistrib`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_of_symmDiff`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_symmDiff`.
* `Papers.«arxiv-0904.0538».summable_tail_rpow_2D_iff_hasStrongLawMoment2D`,
  `Papers.«arxiv-0904.0538».exists_antitone_eta_summable_2D`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 5, Theorem 5.1
`\label{thmas}`, lines 617–645).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Two-Parameter Strong-Law Moment Condition (`HasStrongLawMoment2D`) -/

section MomentCondition

/-- Moment condition for almost sure `(C, α, β)`-summability of a two-parameter i.i.d. random field
with generic variable `X₀`: `E[|X₀|^(1/α)] < ∞` when `α < β`, and
`E[|X₀|^(1/α) * log⁺ |X₀|] < ∞` otherwise. -/
def HasStrongLawMoment2D (α β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) : Prop :=
  if α < β then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
  else Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P

/-- Definitional unfolding of `HasStrongLawMoment2D`. -/
theorem hasStrongLawMoment2D_def (α β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    HasStrongLawMoment2D α β P X₀ =
      if α < β then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
      else Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P := by rfl

/-- Logical equivalence unfolding `HasStrongLawMoment2D`. -/
@[simp, grind =]
theorem hasStrongLawMoment2D_iff (α β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    HasStrongLawMoment2D α β P X₀ ↔
      if α < β then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
      else Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P := by rfl

/-- Off-diagonal evaluation of `HasStrongLawMoment2D` when `α < β`. -/
theorem hasStrongLawMoment2D_of_lt {α β : ℝ} (hαβ : α < β) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasStrongLawMoment2D α β P X₀ ↔ Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P := by
  rw [hasStrongLawMoment2D_def, ite_eq_left_iff.mpr fun h ↦ (h hαβ).elim]

/-- Diagonal evaluation of `HasStrongLawMoment2D` when `α = β`. -/
theorem hasStrongLawMoment2D_of_eq {α β : ℝ} (hαβ : α = β) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasStrongLawMoment2D α β P X₀ ↔
      Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P := by
  subst hαβ; rw [hasStrongLawMoment2D_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl α h).elim]

private lemma hasStrongLawMoment2D_iff_logPow {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasStrongLawMoment2D α β P X₀ ↔
      Integrable (fun ω ↦
        |X₀ ω| ^ (1 / α) * (cesaroLogPlus |X₀ ω|) ^ ((if α < β then 1 else 2) - 1)) P := by
  rw [hasStrongLawMoment2D_def]; by_cases hαβ : α < β <;> simp [hαβ]

/-- `HasStrongLawMoment2D α β P X₀` implies integrability of `|X₀| ^ (1 / α)`. -/
theorem integrable_rpow_of_hasStrongLawMoment2D {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → ℝ} (hα0 : 0 < α) (hX₀ : AEMeasurable X₀ P)
    (hmom : HasStrongLawMoment2D α β P X₀) :
    Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P :=
  integrable_rpow_of_integrable_rpow_mul_log (one_div_pos.mpr hα0) hX₀
    ((hasStrongLawMoment2D_iff_logPow P X₀).mp hmom)

/-- On a finite measure space, `HasStrongLawMoment2D α β P X₀` with `0 < α ≤ 1` implies
integrability of `X₀`. -/
theorem integrable_of_hasStrongLawMoment2D {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hX₀ : AEMeasurable X₀ P) (hmom : HasStrongLawMoment2D α β P X₀) :
    Integrable X₀ P :=
  integrable_of_integrable_rpow ((one_le_div hα0).mpr hα1) hX₀
    (integrable_rpow_of_hasStrongLawMoment2D hα0 hX₀ hmom)

/-- Nonzero scalar invariance of `HasStrongLawMoment2D`. -/
theorem hasStrongLawMoment2D_const_mul_iff {α β c : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → ℝ} (hα0 : 0 < α) (hc : c ≠ 0) (hX₀ : AEMeasurable X₀ P) :
    HasStrongLawMoment2D α β P (fun ω ↦ c * X₀ ω) ↔ HasStrongLawMoment2D α β P X₀ := by
  rw [hasStrongLawMoment2D_iff_logPow, hasStrongLawMoment2D_iff_logPow]
  exact integrable_rpow_mul_cesaroLogPlus_const_mul_iff (one_div_pos.mpr hα0) hc hX₀

/-- Translation invariance of `HasStrongLawMoment2D` on a finite measure space. -/
theorem hasStrongLawMoment2D_sub_const_iff {α β μ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → ℝ} (hα0 : 0 < α) (hX₀ : AEMeasurable X₀ P) :
    HasStrongLawMoment2D α β P (fun ω ↦ X₀ ω - μ) ↔ HasStrongLawMoment2D α β P X₀ := by
  rw [hasStrongLawMoment2D_iff_logPow, hasStrongLawMoment2D_iff_logPow]
  exact integrable_rpow_mul_cesaroLogPlus_sub_const_iff (one_div_pos.mpr hα0) hX₀

/-- Distributional invariance of `HasStrongLawMoment2D`. -/
theorem hasStrongLawMoment2D_congr_identDistrib {α β : ℝ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X₀ : Ω → ℝ} {Y₀ : Ω' → ℝ} (hα0 : 0 < α) (h : IdentDistrib X₀ Y₀ P P') :
    HasStrongLawMoment2D α β P X₀ ↔ HasStrongLawMoment2D α β P' Y₀ := by
  rw [hasStrongLawMoment2D_iff_logPow, hasStrongLawMoment2D_iff_logPow]
  exact (h.comp (((continuous_abs.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hα0.le)).mul
    ((continuous_cesaroLogPlus.comp continuous_abs).pow _)).measurable)).integrable_iff

private lemma rpow_mul_logPow_add_le (d : ℕ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |x + y| ^ r * (cesaroLogPlus |x + y|) ^ (d - 1) ≤
      ((2 : ℝ) ^ r * (cesaroLogPlus 2 + 1) ^ (d - 1)) *
        (|x| ^ r * (cesaroLogPlus |x|) ^ (d - 1) +
          |y| ^ r * (cesaroLogPlus |y|) ^ (d - 1)) := by
  let M : ℝ := max |x| |y|
  have hM_nn : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  have hxy : |x + y| ≤ 2 * M :=
    (abs_add_le x y).trans (by linarith [le_max_left |x| |y|, le_max_right |x| |y|])
  have hp1 : |x + y| ^ r ≤ (2 : ℝ) ^ r * M ^ r := by
    rw [← Real.mul_rpow two_pos.le hM_nn]; exact Real.rpow_le_rpow (abs_nonneg _) hxy hr.le
  have hp2 : (cesaroLogPlus |x + y|) ^ (d - 1) ≤
      (cesaroLogPlus 2 + 1) ^ (d - 1) * (cesaroLogPlus M) ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cesaroLogPlus_nonneg _)
      ((cesaroLogPlus_le_cesaroLogPlus (abs_nonneg _) hxy).trans
        (cesaroLogPlus_const_mul_le two_pos.le hM_nn)) _
  have hM_le : M ^ r * (cesaroLogPlus M) ^ (d - 1) ≤
      |x| ^ r * (cesaroLogPlus |x|) ^ (d - 1) + |y| ^ r * (cesaroLogPlus |y|) ^ (d - 1) := by
    rcases max_choice |x| |y| with hMx | hMy <;> dsimp [M]
    · rw [hMx]; exact le_add_of_nonneg_right
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (cesaroLogPlus_nonneg _) _))
    · rw [hMy]; exact le_add_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (cesaroLogPlus_nonneg _) _))
  have hprod := mul_le_mul hp1 hp2 (pow_nonneg (cesaroLogPlus_nonneg _) _) (by positivity)
  refine hprod.trans (le_trans (by ring_nf; rfl) (mul_le_mul_of_nonneg_left hM_le ?_))
  exact mul_nonneg (by positivity) (pow_nonneg (add_nonneg (cesaroLogPlus_nonneg _) zero_le_one) _)

/-- Fubini transfer of `HasStrongLawMoment2D` from `symmDiff X q₀` on `(Ω × Ω, P.prod P)` to `X₀`
on `(Ω, P)`. -/
theorem hasStrongLawMoment2D_of_symmDiff {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ} {X : ι → Ω → ℝ} {X₀ : Ω → ℝ} {q₀ : ι}
    (hα0 : 0 < α) (hident : IdentDistrib (X q₀) X₀ P P)
    (hsymm_mom : HasStrongLawMoment2D α β (P.prod P) (symmDiff X q₀)) :
    HasStrongLawMoment2D α β P X₀ := by
  let pairX : Bool → Ω → ℝ := fun b ↦ if b then X q₀ else X₀
  have hid_symm : IdentDistrib (symmDiff pairX true) (symmDiff pairX false)
      (P.prod P) (P.prod P) :=
    identDistrib_symmDiff (P := P) (X := pairX) (i₀ := false)
      (fun b ↦ by cases b <;> [exact IdentDistrib.refl hident.aemeasurable_snd; exact hident]) true
  have hpair_true : symmDiff pairX true = symmDiff X q₀ :=
    funext fun p ↦ by simp [pairX, symmDiff_apply]
  have hdiff : HasStrongLawMoment2D α β (P.prod P) (fun p : Ω × Ω ↦ X₀ p.1 - X₀ p.2) := by
    have hc := (hasStrongLawMoment2D_congr_identDistrib (β := β) hα0 hid_symm).mp
      (hpair_true ▸ hsymm_mom)
    rwa [show symmDiff pairX false = fun p : Ω × Ω ↦ X₀ p.1 - X₀ p.2 from
      funext (symmDiff_apply pairX false)] at hc
  rw [hasStrongLawMoment2D_iff_logPow] at hdiff ⊢
  let d : ℕ := if α < β then 1 else 2
  exact integrable_of_integrable_symmDiff
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
      (pow_nonneg (cesaroLogPlus_nonneg _) _))
    (((continuous_abs.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hα0.le)).mul
      ((continuous_cesaroLogPlus.comp continuous_abs).pow (d - 1))).measurable)
    (rpow_mul_logPow_add_le d (one_div_pos.mpr hα0)) hident.aemeasurable_snd hdiff

/-- Forward preservation of `HasStrongLawMoment2D` under product-space symmetrization. -/
theorem hasStrongLawMoment2D_symmDiff {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ} {X : ι → Ω → ℝ} {X₀ : Ω → ℝ} {q₀ : ι}
    (hα0 : 0 < α) (hident : IdentDistrib (X q₀) X₀ P P)
    (hmom : HasStrongLawMoment2D α β P X₀) :
    HasStrongLawMoment2D α β (P.prod P) (symmDiff X q₀) := by
  have hmom_q := (hasStrongLawMoment2D_congr_identDistrib hα0 hident).mpr hmom
  rw [hasStrongLawMoment2D_iff_logPow] at hmom_q ⊢
  let d : ℕ := if α < β then 1 else 2
  let r : ℝ := 1 / α
  have hr : 0 < r := one_div_pos.mpr hα0
  let f : ℝ → ℝ := fun x ↦ |x| ^ r * (cesaroLogPlus |x|) ^ (d - 1)
  have hf_meas : Measurable f :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hr.le).mul
      ((continuous_cesaroLogPlus.comp continuous_abs).pow (d - 1))).measurable
  have hint := ((hmom_q.comp_fst P).add (hmom_q.comp_snd P)).const_mul
    ((2 : ℝ) ^ r * (cesaroLogPlus 2 + 1) ^ (d - 1))
  refine hint.mono' (hf_meas.comp_aemeasurable
    (aemeasurable_symmDiff hident.aemeasurable_fst)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
    (pow_nonneg (cesaroLogPlus_nonneg _) _)), symmDiff_apply]
  have hbound := rpow_mul_logPow_add_le d hr (X q₀ p.1) (-X q₀ p.2)
  have hneg : |-X q₀ p.2| = |X q₀ p.2| := abs_neg _
  rw [hneg] at hbound
  simpa [sub_eq_add_neg, d, r] using hbound

end MomentCondition

/-! ### 2. Two-Dimensional Tail-Series Equivalence and Antitone Truncation Array -/

section TailSeriesAndTruncation

private def box2EquivProdNat : (Fin 2 → ℕ+) ≃ (ℕ × ℕ) where
  toFun n := ((n 0 : ℕ) - 1, (n 1 : ℕ) - 1)
  invFun q := ![q.1.succPNat, q.2.succPNat]
  left_inv n := by
    ext i; fin_cases i <;> exact PNat.eq (by simp [Nat.sub_add_cancel (n _).pos])
  right_inv q := by simp

/-- Two-dimensional hyperbolic tail-probability summability characterization of
`HasStrongLawMoment2D`: for `0 < α ≤ β` and `c > 0`,
`∑_{k,l ≥ 0} P(|X₀| > c (k + 1)^α (l + 1)^β) < ∞` holds if and only if
`HasStrongLawMoment2D α β P X₀` holds. -/
theorem summable_tail_rpow_2D_iff_hasStrongLawMoment2D {α β c : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hc : 0 < c) (hX₀ : AEMeasurable X₀ P) :
    Summable (fun q : ℕ × ℕ ↦
      P.real {ω | c * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X₀ ω|}) ↔
      HasStrongLawMoment2D α β P X₀ := by
  let Y : Ω → ℝ := fun ω ↦ c⁻¹ * hX₀.mk X₀ ω
  have hY_meas : Measurable Y := measurable_const.mul hX₀.measurable_mk
  have hY_ae : (fun ω ↦ c⁻¹ * X₀ ω) =ᵐ[P] Y :=
    hX₀.ae_eq_mk.mono fun ω hω ↦ by dsimp [Y]; rw [hω]
  have hset_eq : ∀ q : ℕ × ℕ,
      P.real {ω | c * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X₀ ω|} =
        P.real {ω | ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |Y ω|} := fun q ↦
    measureReal_congr <| hX₀.ae_eq_mk.mono fun ω hω ↦ by
      simp only [mem_ofPred_eq, Y]
      rw [hω, abs_mul, abs_of_pos (inv_pos.mpr hc), mul_assoc]
      exact (lt_inv_mul_iff₀ hc).symm
  simp_rw [hset_eq]
  rw [← (hasStrongLawMoment2D_congr_identDistrib hα0
      (IdentDistrib.of_ae_eq hY_meas.aemeasurable hY_ae.symm)).trans
      (hasStrongLawMoment2D_const_mul_iff hα0 (inv_ne_zero hc.ne') hX₀)]
  rcases hαβ.eq_or_lt with rfl | hlt
  · rw [hasStrongLawMoment2D_of_eq rfl, ← box2EquivProdNat.summable_iff]
    have hterm : (fun n : Fin 2 → ℕ+ ↦
        P.real {ω | (((box2EquivProdNat n).1 : ℝ) + 1) ^ α *
          (((box2EquivProdNat n).2 : ℝ) + 1) ^ α < |Y ω|}) =
        fun n : Fin 2 → ℕ+ ↦ P.real {ω | (prodPosInt 2 n : ℝ) ^ (1 / (1 / α)) < |Y ω|} := by
      ext n; congr 1; ext ω; simp only [mem_ofPred_eq, one_div_one_div]
      have hprod : (prodPosInt 2 n : ℝ) =
          (((box2EquivProdNat n).1 : ℝ) + 1) * (((box2EquivProdNat n).2 : ℝ) + 1) := by
        rw [prodPosInt_def, Fin.prod_univ_two]
        simp [box2EquivProdNat]
      rw [hprod, Real.mul_rpow (by positivity) (by positivity)]
    rw [Function.comp_def, hterm, summable_measureReal_prodPosInt_rpow_lt_iff_integrable
      (by omega : 1 ≤ 2) (one_div_pos.mpr hα0) hY_meas.aemeasurable]
    simp
  · rw [hasStrongLawMoment2D_of_lt hlt]
    let E : ℕ × ℕ → Set Ω := fun q ↦ {ω | ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |Y ω|}
    have hE_meas : ∀ q, MeasurableSet (E q) := fun q ↦
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hY_meas)
    rw [← tsum_measure_ne_top_iff_summable_measureReal E]
    have hE_ind_eq : ∀ q, P (E q) = ∫⁻ a, (E q).indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) a ∂P :=
      fun q ↦ (lintegral_indicator_one (hE_meas q)).symm
    simp_rw [hE_ind_eq]
    rw [← lintegral_tsum fun q ↦ (measurable_const.indicator (hE_meas q)).aemeasurable]
    have hexp_lt : -β / α < -1 := by rw [neg_div, neg_lt_neg_iff, one_lt_div hα0]; exact hlt
    have hsum_l : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) ^ (-β / α)) :=
      ((Real.summable_nat_rpow.mpr hexp_lt).comp_injective (add_left_injective 1)).congr
        fun l ↦ by simp
    let S : ℝ := ∑' l : ℕ, ((l : ℝ) + 1) ^ (-β / α)
    have hS_pos : 0 < S := hsum_l.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
    have hupper : ∀ ω : Ω,
        (∑' q : ℕ × ℕ, (E q).indicator (1 : Ω → ℝ≥0∞) ω) ≤
          ENNReal.ofReal S * ENNReal.ofReal (|Y ω| ^ (1 / α)) := fun ω ↦ by
      rw [tsum_prod' (f := fun q : ℕ × ℕ ↦ (E q).indicator (1 : Ω → ℝ≥0∞) ω), tsum_comm]
      have hslice : ∀ l : ℕ,
          (∑' k : ℕ, (E (k, l)).indicator (1 : Ω → ℝ≥0∞) ω) ≤
            ENNReal.ofReal (|Y ω| ^ (1 / α) * ((l : ℝ) + 1) ^ (-β / α)) := fun l ↦ by
        let B : ℝ := |Y ω| ^ (1 / α) * ((l : ℝ) + 1) ^ (-β / α)
        have hmem_range : ∀ k : ℕ, ω ∈ E (k, l) → k ∈ Finset.range ⌊B⌋₊ := fun k hk ↦ by
          dsimp [E] at hk
          have hl_pos : 0 < ((l : ℝ) + 1) ^ β := by positivity
          have hk_pos : 0 < (k : ℝ) + 1 := by positivity
          have hY_pos : 0 < |Y ω| := (mul_pos (by positivity) hl_pos).trans hk
          have hrpow := Real.rpow_lt_rpow (by positivity) ((lt_div_iff₀ hl_pos).mpr hk)
            (one_div_pos.mpr hα0)
          rw [← Real.rpow_mul hk_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
            Real.div_rpow hY_pos.le hl_pos.le, div_eq_mul_inv, ← Real.rpow_neg hl_pos.le,
            ← Real.rpow_mul (by positivity), show β * -(1 / α) = -β / α by ring] at hrpow
          have hB_le : (k.succ : ℝ) ≤ B := by
            dsimp [B]
            simpa [Nat.cast_add_one] using hrpow.le
          exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor hB_le))
        rw [tsum_eq_sum (s := Finset.range ⌊B⌋₊) fun k hk ↦
          Set.indicator_of_notMem (fun h ↦ hk (hmem_range k h)) _]
        have hsum_le : ∑ k ∈ Finset.range ⌊B⌋₊, (E (k, l)).indicator (1 : Ω → ℝ≥0∞) ω ≤
            (⌊B⌋₊ : ℝ≥0∞) :=
          (Finset.sum_le_sum fun k _ ↦ by
            by_cases h : ω ∈ E (k, l)
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h]; exact zero_le_one).trans_eq (by simp)
        exact hsum_le.trans
          ((ENNReal.ofReal_natCast ⌊B⌋₊).symm.trans_le
            (ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))))
      refine (tsum_le_tsum hslice).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_l.mul_left _),
        tsum_mul_left, ← ENNReal.ofReal_mul hS_pos.le, mul_comm]
    have hlower : ∀ ω : Ω,
        ENNReal.ofReal (|Y ω| ^ (1 / α)) ≤
          (∑' q : ℕ × ℕ, (E q).indicator (1 : Ω → ℝ≥0∞) ω) + 2 := fun ω ↦ by
      let u : ℝ := |Y ω| ^ (1 / α)
      let N : ℕ := ⌊u⌋₊ - 1
      let s0 : Finset (ℕ × ℕ) :=
        (Finset.range N).map ⟨fun k ↦ (k, 0), fun _ _ h ↦ congrArg Prod.fst h⟩
      have hs0_mem : ∀ q ∈ s0, ω ∈ E q := fun q hq ↦ by
        obtain ⟨k, hk, hq_eq⟩ := Finset.mem_map.mp hq
        have hq_pair : q = (k, 0) := hq_eq.symm
        rw [hq_pair]
        have hkN : k < ⌊u⌋₊ - 1 := Finset.mem_range.mp hk
        have hk1_lt_u : (k : ℝ) + 1 < u := by
          have hk1 : ((k + 1 : ℕ) : ℝ) < u :=
            (Nat.cast_lt.mpr (by omega : k + 1 < ⌊u⌋₊)).trans_le (Nat.floor_le (by positivity))
          simpa [Nat.cast_add_one] using hk1
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hk1_lt_u.le
        have hY_pos : 0 < |Y ω| := by
          by_contra hle; push Not at hle
          have h0 : |Y ω| = 0 := le_antisymm hle (abs_nonneg _)
          dsimp [u] at hu_pos
          rw [h0, Real.zero_rpow (one_div_pos.mpr hα0).ne'] at hu_pos
          exact lt_irrefl 0 hu_pos
        have hrpow := Real.rpow_lt_rpow (by positivity) hk1_lt_u hα0
        dsimp [u] at hrpow
        rw [← Real.rpow_mul hY_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hrpow
        dsimp [E]; simpa using hrpow
      have hcard_le : (N : ℝ≥0∞) ≤ ∑' q : ℕ × ℕ, (E q).indicator (1 : Ω → ℝ≥0∞) ω := by
        refine (le_of_eq ?_).trans (sum_le_tsum s0)
        rw [show (N : ℝ≥0∞) = ∑ _q ∈ s0, (1 : ℝ≥0∞) by simp [s0]]
        exact Finset.sum_congr rfl fun q hq ↦ by rw [Set.indicator_of_mem (hs0_mem q hq)]; rfl
      have hu_le : u ≤ (N : ℝ) + 2 := by
        have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        have h2 : (⌊u⌋₊ : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show ⌊u⌋₊ ≤ N + 1 by omega)
        linarith
      calc ENNReal.ofReal u
          ≤ ENNReal.ofReal ((N : ℝ) + 2) := ENNReal.ofReal_le_ofReal hu_le
        _ = (N : ℝ≥0∞) + 2 := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_two, ENNReal.ofReal_natCast,
              ENNReal.ofReal_ofNat]
        _ ≤ (∑' q : ℕ × ℕ, (E q).indicator (1 : Ω → ℝ≥0∞) ω) + 2 := add_le_add_left hcard_le 2
    have hrpow_meas : Measurable (fun ω ↦ |Y ω| ^ (1 / α)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hα0.le)).measurable.comp
        hY_meas
    rw [← lintegral_ofReal_ne_top_iff_integrable hrpow_meas.aestronglyMeasurable
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine ⟨fun hfin ↦ ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofNat_ne_top (n := 2)⟩)
        ((lintegral_mono hlower).trans_eq ?_),
      fun hfin ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := S)) hfin) ?_⟩
    · have hm_tsum : Measurable (fun ω ↦ ∑' q : ℕ × ℕ, (E q).indicator (1 : Ω → ℝ≥0∞) ω) :=
        Measurable.tsum fun q ↦ measurable_const.indicator (hE_meas q)
      rw [lintegral_add_right _ measurable_const]; simp; rfl
    · rw [← lintegral_const_mul _ hrpow_meas.ennreal_ofReal]
      exact lintegral_mono hupper

/-- Existence of a coordinatewise nonincreasing truncation array `η : ℕ × ℕ → ℝ` valued in `(0, 1)`
that converges to `0` along both `cofinite` and `atTop` and yields summable weighted tail
probabilities under `HasStrongLawMoment2D`. -/
theorem exists_antitone_eta_summable_2D {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hX₀ : AEMeasurable X₀ P)
    (hmom : HasStrongLawMoment2D α β P X₀) :
    ∃ η : ℕ × ℕ → ℝ,
      (∀ q, 0 < η q ∧ η q < 1) ∧
      Antitone η ∧
      Tendsto η Filter.cofinite (𝓝 0) ∧
      Tendsto η atTop (𝓝 0) ∧
      Summable (fun q : ℕ × ℕ ↦
        P.real {ω | η q * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X₀ ω|}) := by
  classical
  let c : ℕ → ℝ := fun r ↦ (1 / 2 : ℝ) ^ (r + 1)
  have hc_pos : ∀ r, 0 < c r := fun _ ↦ by positivity
  have hc_lt1 : ∀ r, c r < 1 := fun r ↦
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 1 r)).trans_lt
      (by norm_num)
  let f : ℕ → ℕ × ℕ → ℝ := fun r q ↦
    P.real {ω | c r * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X₀ ω|}
  have hf_sum : ∀ r, Summable (f r) := fun r ↦
    (summable_tail_rpow_2D_iff_hasStrongLawMoment2D hα0 hαβ (hc_pos r) hX₀).mpr hmom
  let B : ℕ → Finset (ℕ × ℕ) := fun N ↦ Finset.range N ×ˢ Finset.range N
  have hex_N : ∀ r : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : Finset (ℕ × ℕ),
      Disjoint F (B N) → ∑ q ∈ F, f r q ≤ (1 / 2 : ℝ) ^ r := fun r ↦ by
    obtain ⟨S, hS⟩ := hf_sum r
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
      (hS.eventually (Metric.ball_mem_nhds S (by positivity : 0 < (1 / 2 : ℝ) ^ (r + 1))))
    refine ⟨s₀.sup (fun q ↦ max q.1 q.2) + 1, fun N hN F hdisj ↦ ?_⟩
    have hs₀_sub : s₀ ⊆ B N := fun q hq ↦ by
      have hmax : max q.1 q.2 < N :=
        lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hq)) hN
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((le_max_left _ _).trans_lt hmax),
          Finset.mem_range.mpr ((le_max_right _ _).trans_lt hmax)⟩
    have h1 : |∑ q ∈ B N, f r q - S| < (1 / 2 : ℝ) ^ (r + 1) := by
      simpa [Real.dist_eq] using hs₀ (B N) hs₀_sub
    have h2 : |∑ q ∈ B N ∪ F, f r q - S| < (1 / 2 : ℝ) ^ (r + 1) := by
      simpa [Real.dist_eq] using hs₀ (B N ∪ F) (hs₀_sub.trans Finset.subset_union_left)
    have hadd := Finset.sum_union hdisj.symm (f := f r)
    have hle : ∑ q ∈ F, f r q ≤ (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) := by
      linarith [le_abs_self (∑ q ∈ B N ∪ F, f r q - S), neg_abs_le (∑ q ∈ B N, f r q - S)]
    exact hle.trans_eq (by rw [pow_succ]; ring)
  choose N₀ hN₀ using hex_N
  let R : ℕ → ℕ := Nat.rec 0 fun r prev ↦ max (prev + 1) (N₀ (r + 1))
  have hR_strict : StrictMono R := strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (le_max_left (R r + 1) (N₀ (r + 1)))
  have hex_shell : ∀ m : ℕ, ∃ r : ℕ, m < R (r + 1) := fun m ↦
    ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (hR_strict.id_le (m + 1))⟩
  let shellIdx : ℕ → ℕ := fun m ↦ Nat.find (hex_shell m)
  have hshell_lt : ∀ m, m < R (shellIdx m + 1) := fun m ↦ Nat.find_spec (hex_shell m)
  have hshell_ge : ∀ m, R (shellIdx m) ≤ m := fun m ↦ by
    rcases Nat.eq_zero_or_pos (shellIdx m) with h0 | hpos
    · rw [h0]; exact Nat.zero_le m
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hmin := Nat.find_min (hex_shell m) (show r < shellIdx m by omega)
      push Not at hmin; rwa [hr]
  have hshell_mono : Monotone shellIdx := fun m₁ m₂ hm ↦
    Nat.find_min' (hex_shell m₁) (lt_of_le_of_lt hm (hshell_lt m₂))
  have hshell_atTop : Tendsto shellIdx atTop atTop :=
    tendsto_atTop_atTop.mpr fun r ↦ ⟨R r, fun m hm ↦
      Nat.lt_succ_iff.mp (hR_strict.lt_iff_lt.mp (lt_of_le_of_lt hm (hshell_lt m)))⟩
  let η : ℕ × ℕ → ℝ := fun q ↦ c (shellIdx (max q.1 q.2))
  have hmax_cof : Tendsto (fun q : ℕ × ℕ ↦ max q.1 q.2) Filter.cofinite atTop := by
    refine tendsto_atTop.mpr fun M ↦ eventually_cofinite.mpr (((B M).finite_toSet).subset ?_)
    intro q hq; simp only [mem_ofPred_eq, not_le] at hq
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((le_max_left _ _).trans_lt hq),
        Finset.mem_range.mpr ((le_max_right _ _).trans_lt hq)⟩)
  have hmax_atTop : Tendsto (fun q : ℕ × ℕ ↦ max q.1 q.2) atTop atTop :=
    tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr
      ⟨(M, 0), fun q hq ↦ hq.1.trans (le_max_left q.1 q.2)⟩
  have hc_zero : Tendsto c atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  refine ⟨η, fun q ↦ ⟨hc_pos _, hc_lt1 _⟩, fun q₁ q₂ hq ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.add_le_add_right (hshell_mono (max_le_max hq.1 hq.2)) 1),
    (hc_zero.comp hshell_atTop).comp hmax_cof,
    (hc_zero.comp hshell_atTop).comp hmax_atTop, ?_⟩
  refine summable_of_sum_le (fun _ ↦ measureReal_nonneg)
    (c := (∑ q ∈ B (R 1), f 0 q) + 2) fun F ↦ ?_
  let g : ℕ × ℕ → ℕ := fun q ↦ shellIdx (max q.1 q.2)
  let J : ℕ := F.sup g
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (J + 1)) (g := g)
    (fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq))),
    Finset.sum_range_succ']
  have h0_le : (∑ x ∈ F with g x = 0,
      P.real {ω | η x * ((x.1 : ℝ) + 1) ^ α * ((x.2 : ℝ) + 1) ^ β < |X₀ ω|}) ≤
      ∑ q ∈ B (R 1), f 0 q := by
    have heq0 : (∑ x ∈ F with g x = 0,
        P.real {ω | η x * ((x.1 : ℝ) + 1) ^ α * ((x.2 : ℝ) + 1) ^ β < |X₀ ω|}) =
        ∑ x ∈ F with g x = 0, f 0 x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have h0 : shellIdx (max x.1 x.2) = 0 := (Finset.mem_filter.mp hx).2
        dsimp [η, f]; rw [h0]
    rw [heq0]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ measureReal_nonneg)
    have hlt : max x.1 x.2 < R 1 := by
      have h0 : shellIdx (max x.1 x.2) = 0 := (Finset.mem_filter.mp hx).2
      simpa [h0] using hshell_lt (max x.1 x.2)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((le_max_left _ _).trans_lt hlt),
      Finset.mem_range.mpr ((le_max_right _ _).trans_lt hlt)⟩
  have hsucc_le : ∀ r : ℕ, (∑ x ∈ F with g x = r + 1,
      P.real {ω | η x * ((x.1 : ℝ) + 1) ^ α * ((x.2 : ℝ) + 1) ^ β < |X₀ ω|}) ≤
      (1 / 2 : ℝ) ^ (r + 1) := fun r ↦ by
    have heqr : (∑ x ∈ F with g x = r + 1,
        P.real {ω | η x * ((x.1 : ℝ) + 1) ^ α * ((x.2 : ℝ) + 1) ^ β < |X₀ ω|}) =
        ∑ x ∈ F with g x = r + 1, f (r + 1) x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hr1 : shellIdx (max x.1 x.2) = r + 1 := (Finset.mem_filter.mp hx).2
        dsimp [η, f]; rw [hr1]
    rw [heqr]
    refine hN₀ (r + 1) (R (r + 1)) (le_max_right (R r + 1) (N₀ (r + 1))) _
      (Finset.disjoint_left.mpr fun x hx hB ↦ ?_)
    have hge : R (r + 1) ≤ max x.1 x.2 := by
      have hr1 : shellIdx (max x.1 x.2) = r + 1 := (Finset.mem_filter.mp hx).2
      simpa [hr1] using hshell_ge (max x.1 x.2)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hB
    exact not_lt_of_ge hge (max_lt (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
  have hgeom_le : (∑ r ∈ Finset.range J, (1 / 2 : ℝ) ^ (r + 1)) ≤ 2 := by
    refine (le_trans ?_ ((summable_geometric_two).sum_le_tsum (Finset.range (J + 1))
      fun _ _ ↦ by positivity)).trans_eq tsum_geometric_two
    rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (by positivity)
  linarith [(Finset.sum_le_sum fun r _ ↦ hsucc_le r).trans hgeom_le]

end TailSeriesAndTruncation

end Papers.arxiv_0904_0538
