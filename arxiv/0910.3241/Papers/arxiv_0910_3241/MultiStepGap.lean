module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre J. Chorin and Xuemin Tu, "Interpolation and Iteration for Nonlinear Filters",
arXiv:0910.3241 (v1), https://arxiv.org/abs/0910.3241. Original paper copyright (c) 2009
Alexandre J. Chorin and Xuemin Tu, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_0910_3241.SparseObservations

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Step Gap Sampling and Linear Collapse for Sparse Observations

Formalization of the second half of Section 4 ("Sparse observations") of Alexandre J. Chorin and
Xuemin Tu, "Interpolation and Iteration for Nonlinear Filters" (`arXiv:0910.3241v1`,
`CT2arxiv.tex`, lines 548–566), covering joint two-step importance
weighting and inverse-CDF resampling, one-step iteration collapse for linear observations,
multi-step `r`-gap backward trajectory collapse, and a coupled `Fin 2` witness.

## Main declarations

- `Papers.«arxiv-0910.3241».integral_twoStep_implicit_ratio_eq`,
  `Papers.«arxiv-0910.3241».integral_twoStep_cholesky_linearObs_ratio_eq`,
  `Papers.«arxiv-0910.3241».twoStep_resampling_unbiased`,
  `Papers.«arxiv-0910.3241».twoStepIterate`,
  `Papers.«arxiv-0910.3241».twoStepIterate_linear_const_oneStep`,
  `Papers.«arxiv-0910.3241».gapBackTriple`,
  `Papers.«arxiv-0910.3241».quadForm_rGap_collapse`,
  `Papers.«arxiv-0910.3241».exists_twoStep_coupled_fin_two_witness`.

## Source correspondence

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Section 4, lines 548–566):
  `integral_twoStep_implicit_ratio_eq`, `integral_twoStep_cholesky_linearObs_ratio_eq`,
  `twoStep_resampling_unbiased`, `twoStepIterate`, `twoStepIterate_linear_const_oneStep`,
  `gapBackTriple`, `quadForm_rGap_collapse`, `exists_twoStep_coupled_fin_two_witness`.

## Formalization Notes

- `integral_twoStep_implicit_ratio_eq` carries the uniform diffusion upper bound `hGCurr_bdd` from
  `integrable_twoStepUnnormDensityVec` (`Papers/arxiv-0910.3241/SparseObservations.lean`); see
  `Papers/arxiv-0910.3241/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_0910_3241

/-! ### 5. Importance weighting, resampling, 1-step collapse, `r`-gap induction, and witness -/

section WeightingLinearAndRGap
variable {m k : ℕ}

private lemma dotProduct_eq_inner_toLp {n : ℕ} (u v : Fin n → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_le_norm_mul_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : v ⬝ᵥ A *ᵥ v ≤ ‖A‖ * (v ⬝ᵥ v) := by
  have hcs := real_inner_le_norm (WithLp.toLp 2 v) (A.toEuclideanLin (WithLp.toLp 2 v))
  have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner_toLp]
  have hmul : ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫ = v ⬝ᵥ A *ᵥ v := by
    simpa [Matrix.toLin'_apply] using (dotProduct_eq_inner_toLp v (A *ᵥ v)).symm
  rw [hmul] at hcs
  calc v ⬝ᵥ A *ᵥ v ≤ ‖WithLp.toLp 2 v‖ * ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ := hcs
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖A‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le A _) (norm_nonneg _)
    _ = ‖A‖ * (v ⬝ᵥ v) := by rw [← hnorm]; ring

/-- **Joint two-step implicit importance sampling ratio identity** on
`EuclideanSpace ℝ (Fin (m + m))`. -/
theorem integral_twoStep_implicit_ratio_eq (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) {fCurr : (Fin m → ℝ) → Fin m → ℝ}
    {GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {h : (Fin m → ℝ) → Fin k → ℝ}
    (hf : Measurable fCurr) (hG : Measurable GCurr) (hh : Measurable h)
    (hGCurr_unit : ∀ x, IsUnit (GCurr x)) {M : ℝ} (hM : 0 < M)
    (hGCurr_bdd : ∀ x v : Fin m → ℝ, v ⬝ᵥ ((GCurr x)ᵀ * GCurr x) *ᵥ v ≤ M * (v ⬝ᵥ v))
    (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (m + m)) → EuclideanSpace ℝ (Fin (m + m))}
    {ψ' : EuclideanSpace ℝ (Fin (m + m)) →
      EuclideanSpace ℝ (Fin (m + m)) →L[ℝ] EuclideanSpace ℝ (Fin (m + m))}
    {Φ : EuclideanSpace ℝ (Fin (m + m)) → ℝ}
    (hψ_inj : Function.Injective ψ) (hψ_surj : Function.Surjective ψ)
    (hψ' : ∀ ξ, HasFDerivAt ψ (ψ' ξ) ξ)
    (hbridge : ∀ ξ, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ =
      twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q (splitLeft (ψ ξ)) (splitRight (ψ ξ)))
    {c : ℝ} (hc : 0 < c) {φ : EuclideanSpace ℝ (Fin (m + m)) → ℝ}
    (hφ_int : Integrable (fun x ↦
      twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x * φ x) volume) :
    Integrable (fun ξ ↦ c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ)
        (stdGaussian (EuclideanSpace ℝ (Fin (m + m)))) ∧
      Integrable (fun ξ ↦ c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ))
        (stdGaussian (EuclideanSpace ℝ (Fin (m + m)))) ∧
      0 < ∫ ξ, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (m + m)))) ∧
      (∫ ξ, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin (m + m))))) /
          (∫ ξ, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
            ∂(stdGaussian (EuclideanSpace ℝ (Fin (m + m))))) =
        (∫ x, twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x * φ x ∂volume) /
          (∫ x, twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x ∂volume) := by
  have hint_all := integrable_twoStepUnnormDensityVec xPrev fPrev hGPrev hf hG hh hGCurr_unit
    hM hGCurr_bdd bNext Q
  have himg : ψ '' Set.univ = Set.univ := by rw [Set.image_univ, hψ_surj.range_eq]
  have hres := implicitSampling_normalizingConst_pos_and_integrable (m := m + m)
    MeasurableSet.univ hψ_inj.injOn (fun ξ _ ↦ (hψ' ξ).hasFDerivWithinAt)
    (fun ξ _ ↦ hbridge ξ) hc
    (V := fun x ↦ twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q
      (splitLeft x) (splitRight x)) (φ := φ)
    (by rw [himg, Measure.restrict_univ]; exact hint_all.1.aestronglyMeasurable)
    (by rw [himg, Measure.restrict_univ]; exact hint_all.2.1)
    (by rw [himg, Measure.restrict_univ]; exact hint_all.2.2)
    (by rw [IntegrableOn, himg, Measure.restrict_univ]; exact hφ_int)
  simp only [himg, integrableOn_univ, setIntegral_univ] at hres
  simp only [twoStepUnnormDensityVec_apply, twoStepUnnormDensity_apply]
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

/-- Explicit linear-Gaussian two-step Cholesky importance-sampling ratio theorem on
`EuclideanSpace ℝ (Fin (m + m))` for `h(x) = H *ᵥ x` and state-independent `(f₀, G₀)`. -/
theorem integral_twoStep_cholesky_linearObs_ratio_eq (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (f₀ : Fin m → ℝ)
    {G₀ : Matrix (Fin m) (Fin m) ℝ} (hG₀ : IsUnit G₀) (H : Matrix (Fin k) (Fin m) ℝ)
    (bNext : Fin k → ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) {c : ℝ} (hc : 0 < c)
    {φ : EuclideanSpace ℝ (Fin (m + m)) → ℝ}
    (hφ_int : Integrable (fun x ↦
      twoStepUnnormDensityVec xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀)
        (fun x ↦ H *ᵥ x) bNext Q x * φ x) volume) :
    let h := fun x : Fin m → ℝ ↦ H *ᵥ x
    let SNext := twoStepCovNext G₀ H Q
    let LCurr := choleskyFactorOfPosDef (posDef_twoStepCovCurr hGPrev G₀ H hQ)
    let LNext := choleskyFactorOfPosDef (posDef_twoStepCovNext hG₀ H hQ)
    let mBarCurr := twoStepMeanCurr xPrev fPrev GPrev f₀ G₀ H Q bNext
    let mBarNext0 := twoStepMeanNext G₀ H Q f₀ bNext mBarCurr
    let ψ := seqCholeskyMap mBarCurr mBarNext0 LCurr LNext (SNext * (G₀ᵀ * G₀)⁻¹)
    let ΦCurr := twoStepRemCurr xPrev fPrev GPrev f₀ G₀ H Q bNext
    (∫ ξ, c * implicitWeight (fun _ ↦ ΦCurr) (fun _ ↦ LCurr.det * LNext.det) ξ * φ (ψ ξ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin (m + m))))) /
        (∫ ξ, c * implicitWeight (fun _ ↦ ΦCurr) (fun _ ↦ LCurr.det * LNext.det) ξ
          ∂(stdGaussian (EuclideanSpace ℝ (Fin (m + m))))) =
      (∫ x, twoStepUnnormDensityVec xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀) h bNext Q x * φ x
          ∂volume) /
        (∫ x, twoStepUnnormDensityVec xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀) h bNext Q x
          ∂volume) := by
  extract_lets h SNext LCurr LNext mBarCurr mBarNext0 ψ ΦCurr
  let Gcoup := SNext * (G₀ᵀ * G₀)⁻¹
  have hLCurr : IsUnit LCurr := isUnit_choleskyFactorOfPosDef _
  have hLNext : IsUnit LNext := isUnit_choleskyFactorOfPosDef _
  have hdet_ne : (seqBlockMatrix LCurr LNext Gcoup).det ≠ 0 :=
    ((seqBlockMatrix LCurr LNext Gcoup).isUnit_iff_isUnit_det.mp
      (isUnit_seqBlockMatrix hLCurr hLNext Gcoup)).ne_zero
  have hψ_surj : Function.Surjective ψ := fun y ↦
    ⟨((seqBlockMatrix LCurr LNext Gcoup).toEuclideanCLE hdet_ne).symm
      (y - joinVec mBarCurr mBarNext0), by
      dsimp [ψ]; rw [seqCholeskyMap_def]; dsimp only
      rw [← Matrix.toEuclideanCLE_apply (seqBlockMatrix LCurr LNext Gcoup) hdet_ne,
        ContinuousLinearEquiv.apply_symm_apply]; abel⟩
  have hG_bdd : ∀ _ v : Fin m → ℝ, v ⬝ᵥ (G₀ᵀ * G₀) *ᵥ v ≤ (‖G₀ᵀ * G₀‖ + 1) * (v ⬝ᵥ v) :=
    fun _ v ↦ by
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simpa only [Matrix.one_mulVec, star_trivial] using
          (Matrix.PosDef.one (n := Fin m)).posSemidef.dotProduct_mulVec_nonneg v
      nlinarith [dotProduct_le_norm_mul_dotProduct (G₀ᵀ * G₀) v]
  have hbridge : ∀ ξ : EuclideanSpace ℝ (Fin (m + m)), (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + ΦCurr =
      twoStepPotential xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀) h bNext Q
        (splitLeft (ψ ξ)) (splitRight (ψ ξ)) := fun ξ ↦ by
    have hξ : ξ = joinVec (splitLeft ξ) (splitRight ξ) := (joinVec_splitLeft_splitRight ξ).symm
    have hnorm : ‖ξ‖ ^ 2 = (splitLeft ξ ⬝ᵥ splitLeft ξ) + (splitRight ξ ⬝ᵥ splitRight ξ) := by
      conv_lhs => rw [hξ, norm_sq_joinVec]
    have hψ_eval : ψ ξ = joinVec (mBarCurr + LCurr *ᵥ splitLeft ξ)
        (mBarNext0 + Gcoup *ᵥ (LCurr *ᵥ splitLeft ξ) + LNext *ᵥ splitRight ξ) := by
      conv_lhs => rw [hξ]
      exact seqCholeskyMap_joinVec mBarCurr mBarNext0 LCurr LNext Gcoup (splitLeft ξ) (splitRight ξ)
    have hL : splitLeft (ψ ξ) = mBarCurr + LCurr *ᵥ splitLeft ξ := by
      rw [hψ_eval, splitLeft_joinVec]
    have hm_shift : mBarNext0 + Gcoup *ᵥ (LCurr *ᵥ splitLeft ξ) =
        twoStepMeanNext G₀ H Q f₀ bNext (splitLeft (ψ ξ)) := by
      have h1 := twoStepMeanNext_eq_add_coupling G₀ H Q f₀ bNext mBarCurr
      have h2 := twoStepMeanNext_eq_add_coupling G₀ H Q f₀ bNext (splitLeft (ψ ξ))
      conv_rhs at h2 => rw [hL, Matrix.mulVec_add]
      rw [h2]; dsimp [mBarNext0, Gcoup, SNext]; rw [h1]; abel_nf
    have hR : splitRight (ψ ξ) =
        twoStepMeanNext G₀ H Q f₀ bNext (splitLeft (ψ ξ)) + LNext *ᵥ splitRight ξ := by
      calc splitRight (ψ ξ)
          = mBarNext0 + Gcoup *ᵥ (LCurr *ᵥ splitLeft ξ) + LNext *ᵥ splitRight ξ := by
              rw [hψ_eval, splitRight_joinVec]
        _ = _ := by rw [hm_shift]
    have hz_eq : linObsTarget h bNext H (splitRight (ψ ξ)) = bNext := by
      rw [linObsTarget_def]; dsimp [h]; abel
    have hw := twoStepWemiss_of_fixedPoint xPrev fPrev hGPrev (fun _ ↦ f₀) (fun _ ↦ G₀)
      (fun _ ↦ hG₀) h bNext H hQ (splitLeft (ψ ξ)) (splitRight (ψ ξ)) (splitLeft ξ) (splitRight ξ)
      hLCurr hLNext (choleskyFactorOfPosDef_mul_transpose _)
      (choleskyFactorOfPosDef_mul_transpose _) (by rw [hz_eq]; exact hL) (by rw [hz_eq]; exact hR)
    rw [hz_eq] at hw; rw [hnorm, mul_add]; dsimp [ΦCurr]; exact hw
  have hmeas_h : Measurable h := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hratio := integral_twoStep_implicit_ratio_eq xPrev fPrev hGPrev measurable_const
    measurable_const hmeas_h (fun _ ↦ hG₀) (by positivity) hG_bdd bNext Q
    (injective_seqCholeskyMap _ _ hLCurr hLNext Gcoup) hψ_surj
    (fun ξ ↦ (hasFDerivAt_seqCholeskyMap mBarCurr mBarNext0 LCurr LNext Gcoup ξ).1)
    hbridge hc hφ_int
  simp_rw [Matrix.det_toEuclideanCLM, det_seqBlockMatrix] at hratio
  exact hratio.2.2.2

/-- **Unbiased inverse-CDF resampling and ESS bounds** for two-step implicit weights. -/
theorem twoStep_resampling_unbiased {M N : ℕ} [NeZero M] (hN : 0 < N)
    {E X : Type*} (Φ : E → ℝ) (J : E → ℝ) (ξ : Fin M → E) {c : ℝ} (hc : 0 < c)
    (hJ : ∃ i₀ : Fin M, J (ξ i₀) ≠ 0) (x : Fin M → X) (φ : X → ℝ) :
    let w := normalizeWeights (fun i ↦ c * implicitWeight Φ J (ξ i))
    IsProbDist w ∧ w = normalizeWeights (fun i ↦ implicitWeight Φ J (ξ i)) ∧
      1 ≤ effectiveSampleSize w ∧ effectiveSampleSize w ≤ M ∧
      ∫ θ : Fin N → ℝ, (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x (resamplingIndex w (θ k)))
          ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ∑ i : Fin M, normalizeWeights (fun j ↦ implicitWeight Φ J (ξ j)) i * φ (x i) :=
  integral_avg_resampling_implicitWeight_eq hN Φ J ξ hc hJ x φ

section IterateDefs
variable (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ)
  (fCurr : (Fin m → ℝ) → Fin m → ℝ) (GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
  (h : (Fin m → ℝ) → Fin k → ℝ) (HJac : (Fin m → ℝ) → Matrix (Fin k) (Fin m) ℝ)
  (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (ξCurr ξNext : Fin m → ℝ)
  (LCurrFn LNextFn : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)

/-- One iteration step `(xCurr, xNext) ↦ (xCurr', xNext')` of the two-step implicit sampler. -/
noncomputable def twoStepIterateStep (state : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  let HNext := HJac state.2; let zNext := linObsTarget h bNext HNext state.2
  twoStepSimplerSolve
    (twoStepMeanCurr xPrev fPrev GPrev (fCurr state.1) (GCurr state.1) HNext Q zNext)
    (LCurrFn state.1 state.2)
    (twoStepMeanNext (GCurr state.1) HNext Q (fCurr state.1) zNext)
    (LNextFn state.1 state.2) ξCurr ξNext
lemma twoStepIterateStep_def (state : (Fin m → ℝ) × (Fin m → ℝ)) :
    twoStepIterateStep xPrev fPrev GPrev fCurr GCurr h HJac bNext Q ξCurr ξNext
        LCurrFn LNextFn state =
      let HNext := HJac state.2; let zNext := linObsTarget h bNext HNext state.2
      twoStepSimplerSolve
        (twoStepMeanCurr xPrev fPrev GPrev (fCurr state.1) (GCurr state.1) HNext Q zNext)
        (LCurrFn state.1 state.2)
        (twoStepMeanNext (GCurr state.1) HNext Q (fCurr state.1) zNext)
        (LNextFn state.1 state.2) ξCurr ξNext := rfl

/-- Sequence of two-step iterates `(X_j^n, X_j^{n+1})` starting from `(x₀, x₁)`. -/
noncomputable def twoStepIterate (x₀ x₁ : Fin m → ℝ) : ℕ → (Fin m → ℝ) × (Fin m → ℝ)
  | 0 => (x₀, x₁)
  | j + 1 => twoStepIterateStep xPrev fPrev GPrev fCurr GCurr h HJac bNext Q ξCurr ξNext
      LCurrFn LNextFn (twoStepIterate x₀ x₁ j)
@[simp, grind =] lemma twoStepIterate_zero (x₀ x₁ : Fin m → ℝ) :
    twoStepIterate xPrev fPrev GPrev fCurr GCurr h HJac bNext Q ξCurr ξNext
      LCurrFn LNextFn x₀ x₁ 0 = (x₀, x₁) := rfl
@[simp, grind =] lemma twoStepIterate_succ (x₀ x₁ : Fin m → ℝ) (j : ℕ) :
    twoStepIterate xPrev fPrev GPrev fCurr GCurr h HJac bNext Q ξCurr ξNext
        LCurrFn LNextFn x₀ x₁ (j + 1) =
      twoStepIterateStep xPrev fPrev GPrev fCurr GCurr h HJac bNext Q ξCurr ξNext
        LCurrFn LNextFn (twoStepIterate xPrev fPrev GPrev fCurr GCurr h HJac bNext Q ξCurr ξNext
          LCurrFn LNextFn x₀ x₁ j) := rfl

end IterateDefs

/-- **One-step convergence for linear observations and state-independent dynamics**. -/
theorem twoStepIterate_linear_const_oneStep (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (f₀ : Fin m → ℝ)
    {G₀ : Matrix (Fin m) (Fin m) ℝ} (hG₀ : IsUnit G₀) (H : Matrix (Fin k) (Fin m) ℝ)
    (bNext : Fin k → ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) (ξCurr ξNext : Fin m → ℝ)
    {LCurr LNext : Matrix (Fin m) (Fin m) ℝ} (hLCurr : IsUnit LCurr) (hLNext : IsUnit LNext)
    (hfacCurr : LCurr * LCurrᵀ = twoStepCovCurr GPrev G₀ H Q)
    (hfacNext : LNext * LNextᵀ = twoStepCovNext G₀ H Q) (x₀ x₁ : Fin m → ℝ) :
    let iter := twoStepIterate xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀)
      (fun x ↦ H *ᵥ x) (fun _ ↦ H) bNext Q ξCurr ξNext (fun _ _ ↦ LCurr) (fun _ _ ↦ LNext) x₀ x₁
    (∀ j : ℕ, iter (j + 1) = iter 1) ∧
      1 / 2 * (ξCurr ⬝ᵥ ξCurr) + 1 / 2 * (ξNext ⬝ᵥ ξNext) +
          twoStepRemCurr xPrev fPrev GPrev f₀ G₀ H Q bNext =
        twoStepPotential xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀)
          (fun x ↦ H *ᵥ x) bNext Q (iter 1).1 (iter 1).2 := by
  let sol := twoStepSimplerSolve (twoStepMeanCurr xPrev fPrev GPrev f₀ G₀ H Q bNext) LCurr
    (twoStepMeanNext G₀ H Q f₀ bNext) LNext ξCurr ξNext
  have hstep : ∀ s : (Fin m → ℝ) × (Fin m → ℝ),
      twoStepIterateStep xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀) (fun x ↦ H *ᵥ x)
          (fun _ ↦ H) bNext Q ξCurr ξNext (fun _ _ ↦ LCurr) (fun _ _ ↦ LNext) s = sol := fun s ↦ by
    rw [twoStepIterateStep_def]
    have hz : linObsTarget (fun x ↦ H *ᵥ x) bNext H s.2 = bNext := by rw [linObsTarget_def]; abel
    dsimp only; rw [hz]
  have hconst : ∀ j : ℕ, twoStepIterate xPrev fPrev GPrev (fun _ ↦ f₀) (fun _ ↦ G₀)
      (fun x ↦ H *ᵥ x) (fun _ ↦ H) bNext Q ξCurr ξNext (fun _ _ ↦ LCurr) (fun _ _ ↦ LNext)
      x₀ x₁ (j + 1) = sol := fun j ↦ by rw [twoStepIterate_succ, hstep]
  refine ⟨fun j ↦ (hconst j).trans (hconst 0).symm, ?_⟩
  have hz1 : linObsTarget (fun x ↦ H *ᵥ x) bNext H sol.2 = bNext := by rw [linObsTarget_def]; abel
  have hw := twoStepWemiss_of_fixedPoint xPrev fPrev hGPrev (fun _ ↦ f₀) (fun _ ↦ G₀) (fun _ ↦ hG₀)
    (fun x ↦ H *ᵥ x) bNext H hQ sol.1 sol.2 ξCurr ξNext hLCurr hLNext hfacCurr hfacNext
    (by rw [hz1]; rfl) (by rw [hz1]; rfl)
  rw [hz1] at hw; simpa only [hconst 0] using hw

section RGapSection
variable (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (f : ℕ → Fin m → ℝ) (P : ℕ → Matrix (Fin m) (Fin m) ℝ)

/-- Backward-propagated linear-Gaussian observation triplet `(H_k, R_k, z_k)` for an
`(r + 1)`-step trajectory with transitions `x_{k+1} = A_k x_k + f_k + w_k`, `Cov(w_k) = P_k`. -/
noncomputable def gapBackTriple (H : Matrix (Fin k) (Fin m) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (z : Fin k → ℝ) :
    ℕ → ℕ → Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ)
  | 0, _ => (H, R, z)
  | r + 1, j => if r + 1 ≤ j then (H, R, z) else
      gapBackTriple (H * A (r + 1)) (kalmanInnovCov H R (P (r + 1))) (z - H *ᵥ f (r + 1)) r j
@[simp, grind =] lemma gapBackTriple_self (H : Matrix (Fin k) (Fin m) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℝ) (r : ℕ) :
    gapBackTriple A f P H R z r r = (H, R, z) := by
  cases r with | zero => rfl | succ r => simp [gapBackTriple]
lemma gapBackTriple_succ_of_le (H : Matrix (Fin k) (Fin m) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (z : Fin k → ℝ) {r j : ℕ} (hj : j ≤ r) : gapBackTriple A f P H R z (r + 1) j =
      gapBackTriple A f P (H * A (r + 1)) (kalmanInnovCov H R (P (r + 1)))
        (z - H *ᵥ f (r + 1)) r j := by
  simp [gapBackTriple, Nat.not_le.mpr (Nat.lt_succ_of_le hj)]

end RGapSection

/-- Positive definiteness of every backward-propagated innovation covariance in `gapBackTriple`. -/
theorem posDef_gapBackTriple_cov (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (f : ℕ → Fin m → ℝ)
    {P : ℕ → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ j, (P j).PosDef) :
    ∀ (r j : ℕ) (H : Matrix (Fin k) (Fin m) ℝ) {R : Matrix (Fin k) (Fin k) ℝ}, R.PosDef →
      ∀ (z : Fin k → ℝ), (gapBackTriple A f P H R z r j).2.1.PosDef
  | 0, _, _, _, hR, _ => hR
  | r + 1, j, H, R, hR, z => by
      by_cases hj : r + 1 ≤ j
      · simp [gapBackTriple, hj, hR]
      · rw [gapBackTriple_succ_of_le A f P H R z (Nat.le_of_lt_succ (Nat.lt_of_not_ge hj))]
        exact posDef_gapBackTriple_cov A f hP r j (H * A (r + 1))
          (posDef_kalmanInnovCov H (hP (r + 1)).posSemidef hR) (z - H *ᵥ f (r + 1))

/-- **`r`-gap multi-step linear-Gaussian trajectory collapse (induction on `r : ℕ`)**. -/
theorem quadForm_rGap_collapse (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (f : ℕ → Fin m → ℝ)
    {P : ℕ → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ j, (P j).PosDef) (x : ℕ → Fin m → ℝ) :
    ∀ (r : ℕ) (H : Matrix (Fin k) (Fin m) ℝ) {R : Matrix (Fin k) (Fin k) ℝ}, R.PosDef →
      ∀ (z : Fin k → ℝ),
      (∑ j : Fin (r + 1),
          1 / 2 * ((x (j.1 + 1) - A j.1 *ᵥ x j.1 - f j.1) ⬝ᵥ
            (P j.1)⁻¹ *ᵥ (x (j.1 + 1) - A j.1 *ᵥ x j.1 - f j.1))) +
        1 / 2 * ((H *ᵥ x (r + 1) - z) ⬝ᵥ R⁻¹ *ᵥ (H *ᵥ x (r + 1) - z)) =
      (∑ j : Fin (r + 1),
          let tr := gapBackTriple A f P H R z r j.1
          1 / 2 * ((x (j.1 + 1) -
              kalmanPosteriorMean tr.1 (P j.1) tr.2.1 (A j.1 *ᵥ x j.1 + f j.1) tr.2.2) ⬝ᵥ
            (kalmanMeasUpdateCov tr.1 tr.2.1 (P j.1))⁻¹ *ᵥ
              (x (j.1 + 1) -
                kalmanPosteriorMean tr.1 (P j.1) tr.2.1 (A j.1 *ᵥ x j.1 + f j.1) tr.2.2))) +
        (let tr0 := gapBackTriple A f P H R z r 0
        kalmanRemainderQuadForm tr0.1 (P 0) tr0.2.1 (A 0 *ᵥ x 0 + f 0) tr0.2.2) ∧
      0 ≤ (let tr0 := gapBackTriple A f P H R z r 0
        kalmanRemainderQuadForm tr0.1 (P 0) tr0.2.1 (A 0 *ᵥ x 0 + f 0) tr0.2.2)
  | 0, H, R, hR, z => by
      have hsum : ∀ g : Fin 1 → ℝ, (∑ j : Fin 1, g j) = g 0 := fun g ↦
        by rw [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]; rfl
      rw [hsum, hsum]; dsimp only
      rw [Fin.val_zero, zero_add, gapBackTriple_self,
        show x 1 - A 0 *ᵥ x 0 - f 0 = x 1 - (A 0 *ᵥ x 0 + f 0) by abel]
      exact ⟨quadForm_add_meas_eq_posterior_add_remainder H (hP 0) hR (A 0 *ᵥ x 0 + f 0) (x 1) z,
        kalmanRemainderQuadForm_nonneg H (hP 0).posSemidef hR _ _⟩
  | r + 1, H, R, hR, z => by
      let H' := H * A (r + 1); let R' := kalmanInnovCov H R (P (r + 1))
      let z' := z - H *ᵥ f (r + 1)
      have hR' : R'.PosDef := posDef_kalmanInnovCov H (hP (r + 1)).posSemidef hR
      have ih := quadForm_rGap_collapse A f hP x r H' hR' z'
      have hlast := quadForm_add_meas_eq_posterior_add_remainder H (hP (r + 1)) hR
        (A (r + 1) *ᵥ x (r + 1) + f (r + 1)) (x (r + 2)) z
      have hrem_eq : kalmanRemainderQuadForm H (P (r + 1)) R
          (A (r + 1) *ᵥ x (r + 1) + f (r + 1)) z =
          1 / 2 * ((H' *ᵥ x (r + 1) - z') ⬝ᵥ R'⁻¹ *ᵥ (H' *ᵥ x (r + 1) - z')) := by
        rw [kalmanRemainderQuadForm_apply]
        have hneg : z - H *ᵥ (A (r + 1) *ᵥ x (r + 1) + f (r + 1)) = -(H' *ᵥ x (r + 1) - z') := by
          dsimp [H', z']; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
        rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      rw [Fin.sum_univ_castSucc]; nth_rw 2 [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, gapBackTriple_self]
      have htr0 : gapBackTriple A f P H R z (r + 1) 0 = gapBackTriple A f P H' R' z' r 0 :=
        gapBackTriple_succ_of_le A f P H R z (Nat.zero_le r)
      have hsum_eq := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (r + 1))) = Finset.univ)
        fun j _ ↦ congrArg (fun tr :
            Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) ↦
          1 / 2 * ((x (j.1 + 1) -
              kalmanPosteriorMean tr.1 (P j.1) tr.2.1 (A j.1 *ᵥ x j.1 + f j.1) tr.2.2) ⬝ᵥ
            (kalmanMeasUpdateCov tr.1 tr.2.1 (P j.1))⁻¹ *ᵥ
              (x (j.1 + 1) -
                kalmanPosteriorMean tr.1 (P j.1) tr.2.1 (A j.1 *ᵥ x j.1 + f j.1) tr.2.2)))
          (gapBackTriple_succ_of_le A f P H R z (Nat.le_of_lt_succ j.2))
      rw [hsum_eq, htr0, show r + 1 + 1 = r + 2 from rfl,
        show x (r + 2) - A (r + 1) *ᵥ x (r + 1) - f (r + 1) =
          x (r + 2) - (A (r + 1) *ᵥ x (r + 1) + f (r + 1)) by abel]
      rw [hrem_eq] at hlast; exact ⟨by linarith [ih.1, hlast], ih.2⟩

private def witGPrev : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else if i = j then 2 else 1
private def witGCurr : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else if i = j then 3 else 1
private def witQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
private def witH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
private lemma isUnit_witGPrev : IsUnit witGPrev := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [witGPrev]
private lemma isUnit_witGCurr : IsUnit witGCurr := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [witGCurr]
private lemma isUnit_witQ : IsUnit witQ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [witQ]

/-- **Non-vacuous coupled `Fin 2` witness** verifying the two-step quadratic completion, Cholesky
solve, fixed-point remainder, sign-repaired exponentiated identity, and block determinant. -/
theorem exists_twoStep_coupled_fin_two_witness :
    ∃ (GPrev GCurr Q H LCurr LNext : Matrix (Fin 2) (Fin 2) ℝ)
      (xPrev fPrev fCurr bNext ξCurr ξNext xCurr xNext : Fin 2 → ℝ),
      IsUnit GPrev ∧ IsUnit GCurr ∧ IsUnit Q ∧
      (GPrevᵀ * GPrev) 0 1 ≠ 0 ∧ (GCurrᵀ * GCurr) 0 1 ≠ 0 ∧ (Qᵀ * Q) 0 1 ≠ 0 ∧ H 0 1 ≠ 0 ∧
      LCurr.IsLowerTriangular ∧ (∀ i, 0 < LCurr i i) ∧
      LCurr * LCurrᵀ = twoStepCovCurr GPrev GCurr H Q ∧
      LNext.IsLowerTriangular ∧ (∀ i, 0 < LNext i i) ∧
      LNext * LNextᵀ = twoStepCovNext GCurr H Q ∧
      xCurr = twoStepMeanCurr xPrev fPrev GPrev fCurr GCurr H Q bNext + LCurr *ᵥ ξCurr ∧
      xNext = twoStepMeanNext GCurr H Q fCurr bNext xCurr + LNext *ᵥ ξNext ∧
      twoStepLinPotential xPrev fPrev GPrev fCurr GCurr H bNext Q xCurr xNext =
        1 / 2 * (ξCurr ⬝ᵥ ξCurr) + 1 / 2 * (ξNext ⬝ᵥ ξNext) +
          twoStepRemCurr xPrev fPrev GPrev fCurr GCurr H Q bNext ∧
      bmainLHS ξCurr ξNext (twoStepRemCurr xPrev fPrev GPrev fCurr GCurr H Q bNext) =
        repairedBmainRHS xPrev fPrev GPrev (fun _ ↦ fCurr) (fun _ ↦ GCurr)
          (fun x ↦ H *ᵥ x) bNext Q xCurr xNext ∧
      (seqBlockMatrix LCurr LNext (twoStepCovNext GCurr H Q * (GCurrᵀ * GCurr)⁻¹)).det =
        LCurr.det * LNext.det := by
  let hSCurr := posDef_twoStepCovCurr isUnit_witGPrev witGCurr witH isUnit_witQ
  let hSNext := posDef_twoStepCovNext isUnit_witGCurr witH isUnit_witQ
  let LCurr := choleskyFactorOfPosDef hSCurr; let LNext := choleskyFactorOfPosDef hSNext
  let xPrev : Fin 2 → ℝ := ![1, -1]; let fPrev : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let fCurr : Fin 2 → ℝ := ![-1 / 2, 1]; let bNext : Fin 2 → ℝ := ![2, 1]
  let ξCurr : Fin 2 → ℝ := ![1, -1]; let ξNext : Fin 2 → ℝ := ![1 / 2, 1]
  let xCurr := twoStepMeanCurr xPrev fPrev witGPrev fCurr witGCurr witH witQ bNext + LCurr *ᵥ ξCurr
  let xNext := twoStepMeanNext witGCurr witH witQ fCurr bNext xCurr + LNext *ᵥ ξNext
  have hz : linObsTarget (fun x ↦ witH *ᵥ x) bNext witH xNext = bNext := by
    rw [linObsTarget_def]; abel
  let uC := isUnit_choleskyFactorOfPosDef hSCurr; let uN := isUnit_choleskyFactorOfPosDef hSNext
  let fC := choleskyFactorOfPosDef_mul_transpose hSCurr
  let fN := choleskyFactorOfPosDef_mul_transpose hSNext
  have hw := twoStepWemiss_of_fixedPoint xPrev fPrev isUnit_witGPrev (fun _ ↦ fCurr)
    (fun _ ↦ witGCurr) (fun _ ↦ isUnit_witGCurr) (fun x ↦ witH *ᵥ x) bNext witH isUnit_witQ
    xCurr xNext ξCurr ξNext uC uN fC fN (by rw [hz]) (by rw [hz])
  have hbmain := twoStep_bmain_repaired xPrev fPrev isUnit_witGPrev (fun _ ↦ fCurr)
    (fun _ ↦ witGCurr) (fun _ ↦ isUnit_witGCurr) (fun x ↦ witH *ᵥ x) bNext witH isUnit_witQ
    xCurr xNext ξCurr ξNext uC uN fC fN (by rw [hz]) (by rw [hz])
  rw [hz] at hw hbmain
  refine ⟨witGPrev, witGCurr, witQ, witH, LCurr, LNext, xPrev, fPrev, fCurr, bNext,
    ξCurr, ξNext, xCurr, xNext, isUnit_witGPrev, isUnit_witGCurr, isUnit_witQ,
    by simp [witGPrev, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [witGCurr, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [witQ, Matrix.mul_apply, Fin.sum_univ_two], by simp [witH],
    isLowerTriangular_choleskyFactorOfPosDef hSCurr, choleskyFactorOfPosDef_diag_pos hSCurr, fC,
    isLowerTriangular_choleskyFactorOfPosDef hSNext, choleskyFactorOfPosDef_diag_pos hSNext, fN,
    rfl, rfl, (by rw [hw, twoStepLinPotential_apply, twoStepPotential_apply]),
    hbmain, det_seqBlockMatrix _ _ _⟩

end WeightingLinearAndRGap

end Papers.arxiv_0910_3241
