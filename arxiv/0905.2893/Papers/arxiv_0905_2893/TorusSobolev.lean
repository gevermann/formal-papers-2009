module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Sobolev.TorusChannel
public import TauCeti.Analysis.Fourier.Torus.Smooth

import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings

/-!
# Periodic Sobolev Embeddings and Smooth-to-Sobolev Bridges on the 3D Unit Torus

This module establishes the periodic Sobolev product inequality on
$H^1(\mathbb{T}^3)$ (`UnitAddTorus.PeriodicSobolev 3 1 1`), the bridge embedding
smooth real-valued functions on `UnitAddTorus (Fin 3)` into the periodic Sobolev spaces
$H^1(\mathbb{T}^3)$ and $H^2(\mathbb{T}^3)$ with exact Plancherel formulas for their norms in
terms of coordinate partial derivatives, and the resulting smooth $H^1 \times H^1 \to L^2$ and
$H^2 \hookrightarrow L^\infty$ inequalities used in PDE energy estimates.

## Main declarations

* `Papers.arxiv_0905_2893.periodicSobolev_h1_mul_l2_le`: full $H^1(\mathbb{T}^3)$ product estimate
  $\|fg\|_{L^2} \le \|f\|_{L^4}\|g\|_{L^4} \le K \|f\|_{H^1}\|g\|_{H^1}$.
* `Papers.arxiv_0905_2893.ofReal_mem_smoothFunctions`,
  `Papers.arxiv_0905_2893.contDiff_torusLift_torusPartDeriv`,
  `Papers.arxiv_0905_2893.ofReal_torusPartDeriv_eq_lineDeriv`,
  `Papers.arxiv_0905_2893.torusCoeff_sq_torusPartDeriv`: complexification and Fourier-symbol
  identities for coordinate partial derivatives of smooth torus functions.
* `Papers.arxiv_0905_2893.smoothToPeriodicSobolev1`,
  `Papers.arxiv_0905_2893.coeFn_smoothToPeriodicSobolev1`,
  `Papers.arxiv_0905_2893.norm_sq_smoothToPeriodicSobolev1`: canonical embedding of smooth
  functions on `UnitAddTorus (Fin 3)` into `UnitAddTorus.PeriodicSobolev 3 1 1`.
* `Papers.arxiv_0905_2893.smoothToPeriodicSobolev2`,
  `Papers.arxiv_0905_2893.coeFn_smoothToPeriodicSobolev2`,
  `Papers.arxiv_0905_2893.norm_sq_smoothToPeriodicSobolev2`,
  `Papers.arxiv_0905_2893.norm_sq_smoothToPeriodicSobolev2_le`,
  `Papers.arxiv_0905_2893.norm_sq_smoothToPeriodicSobolev2_ge`: canonical embedding of smooth
  functions on `UnitAddTorus (Fin 3)` into `UnitAddTorus.PeriodicSobolev 3 1 2`.
* `Papers.arxiv_0905_2893.exists_smooth_mul_l2_sq_le_h1_sq`: smooth specialization of the
  $H^1(\mathbb{T}^3)$ product estimate in squared integral form.
* `Papers.arxiv_0905_2893.exists_smooth_sq_le_h2_sq`: pointwise $H^2(\mathbb{T}^3) \hookrightarrow
  L^\infty(\mathbb{T}^3)$ bound for smooth functions on `UnitAddTorus (Fin 3)`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Lemma 2.1, eq. (2.12):
    `Papers.arxiv_0905_2893.periodicSobolev_h1_mul_l2_le`,
    `Papers.arxiv_0905_2893.exists_smooth_mul_l2_sq_le_h1_sq`

-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_0905_2893

/-! ### 1. Full $H^1(\mathbb{T}^3)$ Product Estimate -/

private lemma periodicBoxMeasure_one_eq_volume (d : ℕ) :
    UnitAddTorus.periodicBoxMeasure d 1 = (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [UnitAddTorus.periodicBoxMeasure_def, one_pow, ENNReal.ofReal_one, one_smul]

private lemma eLpNorm_periodicBoxMeasure_one {d : ℕ} (fn : UnitAddTorus (Fin d) → ℝ) (p : ℝ≥0∞) :
    eLpNorm fn p (UnitAddTorus.periodicBoxMeasure d 1) = eLpNorm fn p volume :=
  congrArg (fun μ ↦ eLpNorm fn p μ) (periodicBoxMeasure_one_eq_volume d)

private lemma integral_periodicBoxMeasure_one {d : ℕ} (fn : UnitAddTorus (Fin d) → ℝ) :
    ∫ x, fn x ∂(UnitAddTorus.periodicBoxMeasure d 1) = ∫ x, fn x :=
  congrArg (fun μ ↦ ∫ x, fn x ∂μ) (periodicBoxMeasure_one_eq_volume d)

private lemma ae_eq_periodicBoxMeasure_one_iff {d : ℕ} (fn₁ fn₂ : UnitAddTorus (Fin d) → ℝ) :
    (fn₁ =ᵐ[UnitAddTorus.periodicBoxMeasure d 1] fn₂) ↔ fn₁ =ᵐ[volume] fn₂ :=
  iff_of_eq (congrArg (fun μ ↦ fn₁ =ᵐ[μ] fn₂) (periodicBoxMeasure_one_eq_volume d))

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹ : ℝ) := by
    rw [← ENNReal.ofReal_ofNat 4, ENNReal.ofReal_inv_of_pos (by norm_num)]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [h4, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Product estimate on $H^1(\mathbb{T}^3)$**: there exists a uniform constant `K > 0` such that
every `f, g ∈ UnitAddTorus.PeriodicSobolev 3 1 1` satisfy
`‖f * g‖_{L^2} ≤ ‖f‖_{L^4} * ‖g‖_{L^4} ≤ K * ‖f‖_{H^1} * ‖g‖_{H^1}` with respect to `volume`. -/
theorem periodicSobolev_h1_mul_l2_le :
    ∃ K > 0, ∀ f g : UnitAddTorus.PeriodicSobolev 3 1 1,
      eLpNorm (fun x ↦ (f.val : UnitAddTorus (Fin 3) → ℝ) x *
          (g.val : UnitAddTorus (Fin 3) → ℝ) x) 2 volume ≤
        eLpNorm (f.val : UnitAddTorus (Fin 3) → ℝ) 4 volume *
          eLpNorm (g.val : UnitAddTorus (Fin 3) → ℝ) 4 volume ∧
      eLpNorm (f.val : UnitAddTorus (Fin 3) → ℝ) 4 volume *
          eLpNorm (g.val : UnitAddTorus (Fin 3) → ℝ) 4 volume ≤
        ENNReal.ofReal (K * ‖f‖ * ‖g‖) := by
  obtain ⟨C, hC, hsix⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one
      (d := 3) le_rfl 1
  refine ⟨C ^ 2, sq_pos_of_pos hC, fun f g ↦ ?_⟩
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hholder :
      eLpNorm (fun x ↦ (f.val : UnitAddTorus (Fin 3) → ℝ) x *
          (g.val : UnitAddTorus (Fin 3) → ℝ) x) 2 volume ≤
        eLpNorm (f.val : UnitAddTorus (Fin 3) → ℝ) 4 volume *
          eLpNorm (g.val : UnitAddTorus (Fin 3) → ℝ) 4 volume := by
    simpa [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
      eLpNorm_smul_le_mul_eLpNorm_of_pos
        (φ := (f.val : UnitAddTorus (Fin 3) → ℝ))
        (f := (g.val : UnitAddTorus (Fin 3) → ℝ))
        (μ := (volume : Measure (UnitAddTorus (Fin 3))))
        (p := 4) (q := 4) (r := 2) (by norm_num)
  have hfour (u : UnitAddTorus.PeriodicSobolev 3 1 1) :
      eLpNorm (u.val : UnitAddTorus (Fin 3) → ℝ) 4 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
    calc eLpNorm (u.val : UnitAddTorus (Fin 3) → ℝ) 4 volume
        ≤ eLpNorm (u.val : UnitAddTorus (Fin 3) → ℝ) 6 volume :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = eLpNorm (u.val : UnitAddTorus (Fin 3) → ℝ) 6 (UnitAddTorus.periodicBoxMeasure 3 1) :=
          (eLpNorm_periodicBoxMeasure_one (u.val : UnitAddTorus (Fin 3) → ℝ) 6).symm
      _ ≤ ENNReal.ofReal (C * ‖u‖) := (hsix u).2
  refine ⟨hholder, ?_⟩
  calc eLpNorm (f.val : UnitAddTorus (Fin 3) → ℝ) 4 volume *
          eLpNorm (g.val : UnitAddTorus (Fin 3) → ℝ) 4 volume
      ≤ ENNReal.ofReal (C * ‖f‖) * ENNReal.ofReal (C * ‖g‖) :=
        mul_le_mul' (hfour f) (hfour g)
    _ = ENNReal.ofReal ((C * ‖f‖) * (C * ‖g‖)) :=
        (ENNReal.ofReal_mul (mul_nonneg hC.le (norm_nonneg f))).symm
    _ = ENNReal.ofReal (C ^ 2 * ‖f‖ * ‖g‖) := by ring_nf

/-! ### 2. Smooth-to-`PeriodicSobolev` Bridge on `UnitAddTorus (Fin 3)` -/

/-- Complexifying a real-valued function on `UnitAddTorus (Fin d)` whose lift is `C^∞` produces an
element of `TauCeti.UnitAddTorus.smoothFunctions (Fin d)`. -/
theorem ofReal_mem_smoothFunctions {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    (fun z ↦ (f z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have heq : (fun x : Fin d → ℝ ↦ (f fun i ↦ (x i : UnitAddCircle) : ℂ)) =
      Complex.ofRealCLM ∘ TauCeti.UnitAddTorus.torusLift f := by
    funext x
    simp [TauCeti.UnitAddTorus.torusLift_apply]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp hf

/-- Coordinate partial derivatives preserve `C^∞` smoothness of the periodic lift. -/
theorem contDiff_torusLift_torusPartDeriv {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) (i : Fin d) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift (TauCeti.UnitAddTorus.torusPartDeriv f i)) := by
  have heq : TauCeti.UnitAddTorus.torusLift (TauCeti.UnitAddTorus.torusPartDeriv f i) =
      fun y : Fin d → ℝ ↦ fderiv ℝ (TauCeti.UnitAddTorus.torusLift f) y (Pi.single i (1 : ℝ)) := by
    funext y
    rw [TauCeti.UnitAddTorus.torusLift_apply]
    exact TauCeti.UnitAddTorus.torusPartDeriv_coe_eq_fderiv (hf.differentiable (by simp) y)
  rw [heq]
  exact (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

/-- The complexified coordinate partial derivative `torusPartDeriv f i` equals the directional
derivative `UnitAddTorus.lineDeriv` of `fun z ↦ (f z : ℂ)` along `Pi.single i 1`. -/
theorem ofReal_torusPartDeriv_eq_lineDeriv {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) (i : Fin d) :
    (fun z ↦ (TauCeti.UnitAddTorus.torusPartDeriv f i z : ℂ)) =
      UnitAddTorus.lineDeriv (fun z ↦ (f z : ℂ)) (Pi.single i 1) := by
  funext z
  have h1 : HasDerivAt (fun s : ℝ ↦ f (z + Pi.single i (s : UnitAddCircle)))
      (TauCeti.UnitAddTorus.torusPartDeriv f i z) 0 := by
    have h := TauCeti.UnitAddTorus.hasDerivAt_torus_single (hf.of_le (by simp)) i z 0
    simpa only [QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] using h
  have h1C : HasDerivAt (fun s : ℝ ↦ (f (z + Pi.single i (s : UnitAddCircle)) : ℂ))
      (TauCeti.UnitAddTorus.torusPartDeriv f i z : ℂ) 0 :=
    h1.ofReal_comp
  let w : Fin d → ℝ := Pi.single i 1
  have h2C : HasDerivAt
      (fun t : ℝ ↦ (f (z + fun j ↦ ((t * w j : ℝ) : UnitAddCircle)) : ℂ))
      (UnitAddTorus.lineDeriv (fun y ↦ (f y : ℂ)) w z) 0 :=
    UnitAddTorus.hasDerivAt_lineDeriv (ofReal_mem_smoothFunctions hf) w (z := z)
  have hcurve :
      (fun t : ℝ ↦ (f (z + fun j ↦ ((t * w j : ℝ) : UnitAddCircle)) : ℂ)) =
        fun s : ℝ ↦ (f (z + Pi.single i (s : UnitAddCircle)) : ℂ) := by
    funext s
    congr 2
    ext j
    by_cases hj : j = i
    · subst hj; simp [w, Pi.single_eq_same]
    · simp [w, Pi.single_eq_of_ne hj]
  rw [hcurve] at h2C
  exact h1C.unique h2C

private lemma mFourierCoeff_ofReal_re_im {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) (k : Fin d → ℤ) :
    (UnitAddTorus.mFourierCoeff (fun z ↦ (g z : ℂ)) k).re = UnitAddTorus.torusCosCoeff g k ∧
    (UnitAddTorus.mFourierCoeff (fun z ↦ (g z : ℂ)) k).im = UnitAddTorus.torusSinCoeff g k := by
  have hint : Integrable (fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-k) z • (g z : ℂ)) :=
    ((UnitAddTorus.mFourier (-k)).continuous.smul
      (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, UnitAddTorus.torusCosCoeff_def,
      show (∫ z, UnitAddTorus.mFourier (-k) z • (g z : ℂ)).re =
        Complex.reCLM (∫ z, UnitAddTorus.mFourier (-k) z • (g z : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp [Complex.mul_re, smul_eq_mul])
  · rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, UnitAddTorus.torusSinCoeff_def,
      show (∫ z, UnitAddTorus.mFourier (-k) z • (g z : ℂ)).im =
        Complex.imCLM (∫ z, UnitAddTorus.mFourier (-k) z • (g z : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp [Complex.mul_im, smul_eq_mul])

private lemma norm_sq_mFourierCoeff_ofReal {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) (k : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (fun z ↦ (g z : ℂ)) k‖ ^ 2 =
      UnitAddTorus.torusCosCoeff g k ^ 2 + UnitAddTorus.torusSinCoeff g k ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,
    (mFourierCoeff_ofReal_re_im hg k).1, (mFourierCoeff_ofReal_re_im hg k).2]
  ring

/-- Squared Fourier-mode magnitude of a coordinate partial derivative: for every smooth real
function `f` on `UnitAddTorus (Fin d)`, coordinate `i`, and wavevector `k`,
`c_k(∂_i f)² + s_k(∂_i f)² = (2π k_i)² (c_k(f)² + s_k(f)²)`. -/
theorem torusCoeff_sq_torusPartDeriv {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) (i : Fin d) (k : Fin d → ℤ) :
    UnitAddTorus.torusCosCoeff (TauCeti.UnitAddTorus.torusPartDeriv f i) k ^ 2 +
        UnitAddTorus.torusSinCoeff (TauCeti.UnitAddTorus.torusPartDeriv f i) k ^ 2 =
      (2 * Real.pi * (k i : ℝ)) ^ 2 *
        (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2) := by
  have hf_cont : Continuous f :=
    TauCeti.UnitAddTorus.continuous_of_continuous_torusLift hf.continuous
  have hfi_cont : Continuous (TauCeti.UnitAddTorus.torusPartDeriv f i) :=
    TauCeti.UnitAddTorus.continuous_torusPartDeriv (hf.of_le (by simp)) i
  rw [← norm_sq_mFourierCoeff_ofReal hfi_cont k, ← norm_sq_mFourierCoeff_ofReal hf_cont k,
    ofReal_torusPartDeriv_eq_lineDeriv hf i,
    UnitAddTorus.mFourierCoeff_lineDeriv (ofReal_mem_smoothFunctions hf) (Pi.single i (1 : ℝ)) k,
    norm_mul, mul_pow]
  congr 1
  have hsum : ∑ j : Fin d, (k j : ℂ) * ((Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℂ) = (k i : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  have hfactor : (2 * (Real.pi : ℂ) * I * (k i : ℂ)) =
      ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hfactor, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]

private lemma hasSum_torusCoeff_sq_eq_integral_sq {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) :
    HasSum (fun k : Fin d → ℤ ↦ UnitAddTorus.torusCosCoeff g k ^ 2 +
        UnitAddTorus.torusSinCoeff g k ^ 2)
      (∫ x : UnitAddTorus (Fin d), (g x) ^ 2) := by
  have hmem : MemLp g 2 (UnitAddTorus.periodicBoxMeasure d 1) :=
    hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  let u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1) := hmem.toLp g
  have hu_ae : (u : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] g :=
    (ae_eq_periodicBoxMeasure_one_iff _ _).1 hmem.coeFn_toLp
  have hnorm : ‖u‖ ^ 2 = ∫ x : UnitAddTorus (Fin d), (g x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_periodicBoxMeasure_one
        fun a ↦ ⟪(u : UnitAddTorus (Fin d) → ℝ) a, (u : UnitAddTorus (Fin d) → ℝ) a⟫_ℝ]
    exact integral_congr_ae (hu_ae.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])
  have hparseval := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure (d := d) zero_lt_one u
  rw [hnorm] at hparseval
  refine hparseval.congr_fun fun k ↦ ?_
  rw [one_pow, one_mul,
    UnitAddTorus.torusCosCoeff_congr_ae hu_ae k,
    UnitAddTorus.torusSinCoeff_congr_ae hu_ae k]

private lemma hasSum_freq_torusCoeff_sq {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    HasSum (fun k : Fin 3 → ℤ ↦ UnitAddTorus.periodicFreqSq 1 k *
        (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
      (∑ i : Fin 3, ∫ x : UnitAddTorus (Fin 3),
        (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) := by
  have hi (i : Fin 3) :
      HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi * (k i : ℝ)) ^ 2 *
          (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
        (∫ x : UnitAddTorus (Fin 3), (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) :=
    (hasSum_torusCoeff_sq_eq_integral_sq
      (TauCeti.UnitAddTorus.continuous_torusPartDeriv (hf.of_le (by simp)) i)).congr_fun
      fun k ↦ (torusCoeff_sq_torusPartDeriv hf i k).symm
  refine (hasSum_sum fun i _ ↦ hi i).congr_fun fun k ↦ ?_
  rw [UnitAddTorus.periodicFreqSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_one]

private lemma hasSum_freq_sq_torusCoeff_sq {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    HasSum (fun k : Fin 3 → ℤ ↦ UnitAddTorus.periodicFreqSq 1 k ^ 2 *
        (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
      (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x : UnitAddTorus (Fin 3),
          (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2) := by
  have hij (i j : Fin 3) :
      HasSum (fun k : Fin 3 → ℤ ↦
          (2 * Real.pi * (k i : ℝ)) ^ 2 * (2 * Real.pi * (k j : ℝ)) ^ 2 *
            (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
        (∫ x : UnitAddTorus (Fin 3),
          (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2) := by
    have hfj := contDiff_torusLift_torusPartDeriv hf j
    refine (hasSum_torusCoeff_sq_eq_integral_sq
      (TauCeti.UnitAddTorus.continuous_torusPartDeriv (hfj.of_le (by simp)) i)).congr_fun
      fun k ↦ ?_
    rw [torusCoeff_sq_torusPartDeriv hfj i k, torusCoeff_sq_torusPartDeriv hf j k, mul_assoc]
  have hinner (i : Fin 3) :
      HasSum (fun k : Fin 3 → ℤ ↦
          (2 * Real.pi * (k i : ℝ)) ^ 2 * UnitAddTorus.periodicFreqSq 1 k *
            (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
        (∑ j : Fin 3, ∫ x : UnitAddTorus (Fin 3),
          (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2) := by
    refine (hasSum_sum fun j _ ↦ hij i j).congr_fun fun k ↦ ?_
    rw [UnitAddTorus.periodicFreqSq_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_one]
  refine (hasSum_sum fun i _ ↦ hinner i).congr_fun fun k ↦ ?_
  rw [sq, UnitAddTorus.periodicFreqSq_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_one]

private lemma hasSum_h1_smooth {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    HasSum (fun k : Fin 3 → ℤ ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 *
        (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
      ((∫ x : UnitAddTorus (Fin 3), (f x) ^ 2) +
        ∑ i : Fin 3,
          ∫ x : UnitAddTorus (Fin 3), (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) := by
  have h0 := hasSum_torusCoeff_sq_eq_integral_sq
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift hf.continuous)
  refine (h0.add (hasSum_freq_torusCoeff_sq hf)).congr_fun fun k ↦ ?_
  ring

private lemma hasSum_h2_smooth {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    HasSum (fun k : Fin 3 → ℤ ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 *
        (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
      ((∫ x : UnitAddTorus (Fin 3), (f x) ^ 2) +
        2 * (∑ i : Fin 3,
          ∫ x : UnitAddTorus (Fin 3), (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : UnitAddTorus (Fin 3),
            (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2) := by
  have h0 := hasSum_torusCoeff_sq_eq_integral_sq
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift hf.continuous)
  have h1 := (hasSum_freq_torusCoeff_sq hf).mul_left 2
  have h2 := hasSum_freq_sq_torusCoeff_sq hf
  refine ((h0.add h1).add h2).congr_fun fun k ↦ ?_
  ring

/-- Canonical embedding of a smooth real-valued function on `UnitAddTorus (Fin 3)` into the
periodic Sobolev space `UnitAddTorus.PeriodicSobolev 3 1 1` ($H^1(\mathbb{T}^3)$). -/
def smoothToPeriodicSobolev1 (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    UnitAddTorus.PeriodicSobolev 3 1 1 :=
  have hmem : MemLp f 2 (UnitAddTorus.periodicBoxMeasure 3 1) :=
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift
      hf.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hae : (hmem.toLp f : UnitAddTorus (Fin 3) → ℝ) =ᵐ[volume] f :=
    (ae_eq_periodicBoxMeasure_one_iff _ _).1 hmem.coeFn_toLp
  ⟨hmem.toLp f, by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    exact (hasSum_h1_smooth hf).summable.congr fun k ↦ by
      rw [UnitAddTorus.torusCosCoeff_congr_ae hae k, UnitAddTorus.torusSinCoeff_congr_ae hae k]⟩

/-- The underlying `L²` function of `smoothToPeriodicSobolev1 f hf` agrees almost everywhere with
`f`. -/
theorem coeFn_smoothToPeriodicSobolev1 (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    ((smoothToPeriodicSobolev1 f hf).val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[volume] f := by
  have hmem : MemLp f 2 (UnitAddTorus.periodicBoxMeasure 3 1) :=
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift
      hf.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  exact (ae_eq_periodicBoxMeasure_one_iff _ _).1 hmem.coeFn_toLp

/-- Exact $H^1(\mathbb{T}^3)$ squared-norm identity for `smoothToPeriodicSobolev1 f hf` in terms of
`f` and its first-order coordinate partial derivatives. -/
theorem norm_sq_smoothToPeriodicSobolev1 (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    ‖smoothToPeriodicSobolev1 f hf‖ ^ 2 =
      (∫ x, (f x) ^ 2) +
        ∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2 := by
  have hae := coeFn_smoothToPeriodicSobolev1 f hf
  have hnorm := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq (smoothToPeriodicSobolev1 f hf)
  have hnorm' : HasSum (fun k : Fin 3 → ℤ ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 *
      (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
      (‖smoothToPeriodicSobolev1 f hf‖ ^ 2) :=
    hnorm.congr_fun fun k ↦ by
      rw [one_pow, one_mul,
        UnitAddTorus.torusCosCoeff_congr_ae hae k,
        UnitAddTorus.torusSinCoeff_congr_ae hae k]
  exact hnorm'.unique (hasSum_h1_smooth hf)

/-- Canonical embedding of a smooth real-valued function on `UnitAddTorus (Fin 3)` into the
periodic Sobolev space `UnitAddTorus.PeriodicSobolev 3 1 2` ($H^2(\mathbb{T}^3)$). -/
def smoothToPeriodicSobolev2 (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    UnitAddTorus.PeriodicSobolev 3 1 2 :=
  have hmem : MemLp f 2 (UnitAddTorus.periodicBoxMeasure 3 1) :=
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift
      hf.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hae : (hmem.toLp f : UnitAddTorus (Fin 3) → ℝ) =ᵐ[volume] f :=
    (ae_eq_periodicBoxMeasure_one_iff _ _).1 hmem.coeFn_toLp
  ⟨hmem.toLp f, by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    exact (hasSum_h2_smooth hf).summable.congr fun k ↦ by
      rw [UnitAddTorus.torusCosCoeff_congr_ae hae k, UnitAddTorus.torusSinCoeff_congr_ae hae k]⟩

/-- The underlying `L²` function of `smoothToPeriodicSobolev2 f hf` agrees almost everywhere with
`f`. -/
theorem coeFn_smoothToPeriodicSobolev2 (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    ((smoothToPeriodicSobolev2 f hf).val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[volume] f := by
  have hmem : MemLp f 2 (UnitAddTorus.periodicBoxMeasure 3 1) :=
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift
      hf.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  exact (ae_eq_periodicBoxMeasure_one_iff _ _).1 hmem.coeFn_toLp

/-- Exact $H^2(\mathbb{T}^3)$ squared-norm identity for `smoothToPeriodicSobolev2 f hf` in terms of
`f`, its first-order partial derivatives, and its second-order partial derivatives. -/
theorem norm_sq_smoothToPeriodicSobolev2 (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    ‖smoothToPeriodicSobolev2 f hf‖ ^ 2 =
      (∫ x, (f x) ^ 2) +
        2 * (∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2 := by
  have hae := coeFn_smoothToPeriodicSobolev2 f hf
  have hnorm := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq (smoothToPeriodicSobolev2 f hf)
  have hnorm' : HasSum (fun k : Fin 3 → ℤ ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 *
      (UnitAddTorus.torusCosCoeff f k ^ 2 + UnitAddTorus.torusSinCoeff f k ^ 2))
      (‖smoothToPeriodicSobolev2 f hf‖ ^ 2) :=
    hnorm.congr_fun fun k ↦ by
      rw [one_pow, one_mul,
        UnitAddTorus.torusCosCoeff_congr_ae hae k,
        UnitAddTorus.torusSinCoeff_congr_ae hae k]
  exact hnorm'.unique (hasSum_h2_smooth hf)

/-- Upper bound comparing `‖smoothToPeriodicSobolev2 f hf‖ ^ 2` to twice the sum of the squared
`L²` norms of `f` and its first- and second-order coordinate partial derivatives. -/
theorem norm_sq_smoothToPeriodicSobolev2_le (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    ‖smoothToPeriodicSobolev2 f hf‖ ^ 2 ≤
      2 * ((∫ x, (f x) ^ 2) +
        (∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2) := by
  rw [norm_sq_smoothToPeriodicSobolev2 f hf]
  have h0 : 0 ≤ ∫ x : UnitAddTorus (Fin 3), (f x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x : UnitAddTorus (Fin 3),
        (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Lower bound comparing `‖smoothToPeriodicSobolev2 f hf‖ ^ 2` to the sum of the squared `L²`
norms of `f` and its first- and second-order coordinate partial derivatives. -/
theorem norm_sq_smoothToPeriodicSobolev2_ge (f : UnitAddTorus (Fin 3) → ℝ)
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f)) :
    ((∫ x, (f x) ^ 2) +
      (∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) +
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv f j) i x) ^ 2) ≤
      ‖smoothToPeriodicSobolev2 f hf‖ ^ 2 := by
  rw [norm_sq_smoothToPeriodicSobolev2 f hf]
  have h1 : 0 ≤ ∑ i : Fin 3, ∫ x : UnitAddTorus (Fin 3),
      (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! ### 3. Smooth Corollaries for PDE Energy Estimates -/

/-- **Smooth $H^1(\mathbb{T}^3)$ product estimate**: there exists a uniform constant `K > 0` such
that for all smooth real-valued functions `f, g` on `UnitAddTorus (Fin 3)`,
`∫ (f * g)² ≤ K * (∫ f² + ∑_i ∫ (∂_i f)²) * (∫ g² + ∑_i ∫ (∂_i g)²)`. -/
theorem exists_smooth_mul_l2_sq_le_h1_sq :
    ∃ K > 0, ∀ f g : UnitAddTorus (Fin 3) → ℝ,
      ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f) →
      ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g) →
      (∫ x, (f x * g x) ^ 2) ≤
        K * ((∫ x, (f x) ^ 2) +
            ∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) *
          ((∫ x, (g x) ^ 2) +
            ∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv g i x) ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := periodicSobolev_h1_mul_l2_le
  refine ⟨C ^ 2, sq_pos_of_pos hC, fun f g hf hg ↦ ?_⟩
  let u := smoothToPeriodicSobolev1 f hf
  let v := smoothToPeriodicSobolev1 g hg
  have hfg_cont : Continuous fun x : UnitAddTorus (Fin 3) ↦ f x * g x :=
    (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift hf.continuous).mul
      (TauCeti.UnitAddTorus.continuous_of_continuous_torusLift hg.continuous)
  have hae_mul :
      (fun x ↦ (u.val : UnitAddTorus (Fin 3) → ℝ) x *
          (v.val : UnitAddTorus (Fin 3) → ℝ) x) =ᵐ[volume]
        fun x ↦ f x * g x := by
    filter_upwards [coeFn_smoothToPeriodicSobolev1 f hf, coeFn_smoothToPeriodicSobolev1 g hg] with
      x hx hy
    rw [hx, hy]
  have heLp : eLpNorm (fun x ↦ f x * g x) 2 volume ≤ ENNReal.ofReal (C * ‖u‖ * ‖v‖) := by
    rw [← eLpNorm_congr_ae hae_mul]
    exact (hbd u v).1.trans (hbd u v).2
  have hlint : ∫⁻ x : UnitAddTorus (Fin 3), ‖f x * g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C * ‖u‖ * ‖v‖) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      hfg_cont.aestronglyMeasurable] at heLp
    simp only [ENNReal.toReal_ofNat, one_div] at heLp
    exact (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).1 heLp
  have hlhs : ∫⁻ x : UnitAddTorus (Fin 3), ‖f x * g x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x : UnitAddTorus (Fin 3), (f x * g x) ^ 2) := by
    have hpt : (fun x : UnitAddTorus (Fin 3) ↦ ‖f x * g x‖ₑ ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal ((f x * g x) ^ 2) := by
      funext x
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    have hint : Integrable (fun x : UnitAddTorus (Fin 3) ↦ (f x * g x) ^ 2) :=
      (Continuous.pow hfg_cont 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hrhs : ENNReal.ofReal (C * ‖u‖ * ‖v‖) ^ (2 : ℝ) =
      ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity) 2]
  rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hlint
  calc ∫ x, (f x * g x) ^ 2
      ≤ (C * ‖u‖ * ‖v‖) ^ 2 := hlint
    _ = C ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ = C ^ 2 * ((∫ x, (f x) ^ 2) +
            ∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv f i x) ^ 2) *
          ((∫ x, (g x) ^ 2) +
            ∑ i : Fin 3, ∫ x, (TauCeti.UnitAddTorus.torusPartDeriv g i x) ^ 2) := by
        rw [norm_sq_smoothToPeriodicSobolev1 f hf, norm_sq_smoothToPeriodicSobolev1 g hg]

/-- **Smooth Sobolev embedding $H^2(\mathbb{T}^3) \hookrightarrow L^\infty(\mathbb{T}^3)$**:
there exists a uniform constant `K > 0` such that every smooth real-valued function `f` on
`UnitAddTorus (Fin 3)` satisfies `(f x)² ≤ K * (‖f‖_{L²}² + ‖∇f‖_{L²}² + ‖D²f‖_{L²}²)` at every
point `x : UnitAddTorus (Fin 3)`. -/
theorem exists_smooth_sq_le_h2_sq :
    ∃ K > 0, ∀ f : UnitAddTorus (Fin 3) → ℝ,
      ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f) →
      ∀ x : UnitAddTorus (Fin 3),
        (f x) ^ 2 ≤
          K * ((∫ y, (f y) ^ 2) +
            (∑ i : Fin 3, ∫ y, (TauCeti.UnitAddTorus.torusPartDeriv f i y) ^ 2) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              ∫ y, (TauCeti.UnitAddTorus.torusPartDeriv
                (TauCeti.UnitAddTorus.torusPartDeriv f j) i y) ^ 2) := by
  obtain ⟨C, hC, hrep⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_continuous_rep_and_sup_bound
      (d := 3) (m := 2) (by decide) 1
  refine ⟨2 * C ^ 2, by positivity, fun f hf x ↦ ?_⟩
  let u := smoothToPeriodicSobolev2 f hf
  obtain ⟨uCont, hae, hpt⟩ := hrep u
  have hae_vol : (u.val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[volume] uCont :=
    (ae_eq_periodicBoxMeasure_one_iff _ _).1 hae
  have hfae : f =ᵐ[volume] uCont := (coeFn_smoothToPeriodicSobolev2 f hf).symm.trans hae_vol
  have hf_cont : Continuous f :=
    TauCeti.UnitAddTorus.continuous_of_continuous_torusLift hf.continuous
  have hfeq : f = uCont := (hf_cont.ae_eq_iff_eq volume uCont.continuous).1 hfae
  have hpt_f : |f x| ≤ C * ‖u‖ := by
    rw [hfeq]
    exact hpt x
  calc (f x) ^ 2
      = |f x| ^ 2 := (sq_abs (f x)).symm
    _ ≤ (C * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpt_f 2
    _ = C ^ 2 * ‖u‖ ^ 2 := by ring
    _ ≤ C ^ 2 * (2 * ((∫ y, (f y) ^ 2) +
          (∑ i : Fin 3, ∫ y, (TauCeti.UnitAddTorus.torusPartDeriv f i y) ^ 2) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ y, (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv f j) i y) ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_sq_smoothToPeriodicSobolev2_le f hf) (sq_nonneg C)
    _ = 2 * C ^ 2 * ((∫ y, (f y) ^ 2) +
          (∑ i : Fin 3, ∫ y, (TauCeti.UnitAddTorus.torusPartDeriv f i y) ^ 2) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ y, (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv f j) i y) ^ 2) := by ring

end Papers.arxiv_0905_2893
