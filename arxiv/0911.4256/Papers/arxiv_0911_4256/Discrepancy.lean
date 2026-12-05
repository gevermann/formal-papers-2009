module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Kudryashov, V. I. Reshetnyak,
   "Improved variational approach for the Cornell potential", arXiv:0911.4256 (v1),
   https://arxiv.org/abs/0911.4256v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0911_4256.VirialVariational

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Integral Discrepancy, Eigenfunction Criterion, Stationarity, and Kinetic Expectation

Formalizes the squared-Hamiltonian expectation `E^(2)_{l,n}(b)` (Equation (10)), the integral
discrepancy `d_{l,n}(b)` (Equation (11)) and local discrepancy `D_{l,n}(b, r)` (Equation (12)),
the Hilbert-space identity `d_{l,n}(b) = ⟨D_{l,n}(b) | D_{l,n}(b)⟩ = ‖D_{l,n}(b)‖²` (Equation
(13)), the Rayleigh–Ritz / Cauchy–Schwarz bound `|E^(1)| ≤ E^(2)` and `0 ≤ d_{l,n}(b)`, the
iff characterization `d_{l,n}(b) = 0 ↔` exact eigenfunction on `(0, ∞)`, stationarity
consequences for Equations (14)–(15), the radial kinetic expectation `⟨v²⟩_{l,n}` (Equation (16)),
and a concrete strictly-positive discrepancy witness for the linear potential (`k = 0, l = 0,
n = 0, b = 1`).

## Main declarations

* `continuousOn_cornellSchrodingerOp_trialWave`, `continuousOn_localDiscrepancy`,
  `memLp_localDiscrepancy`, `localDiscrepancyL2`: regularity and `L²((0, ∞))` membership.
* `integral_sq_cornellSchrodingerOp_sub_mul_reducedWave`,
  `energyFirst_sq_le_hamiltonianSqExpectation`, `abs_energyFirst_le_energySecond`:
  Rayleigh–Ritz variance identity and `|E^(1)| ≤ E^(2)`.
* `integral_localDiscrepancy_sq_eq`, `norm_localDiscrepancyL2_sq_eq`, `integralDiscrepancy_nonneg`:
  Equation (13) `d_{l,n}(b) = ‖D_{l,n}(b)‖² ≥ 0`.
* `hamiltonianSqExpectation_eq_energyFirst_sq_iff`, `energySecond_eq_abs_energyFirst_iff`,
  `integralDiscrepancy_eq_zero_iff_eigenfunction`: exact eigenfunction characterization.
* `isMinimalDiscrepancyPoint_of_isLocalMin`, `isMinimalSensitivityPoint_of_isLocalMin`:
  first-order optimality for Equations (14)–(15).
* `integrableOn_deriv_reducedWave_sq`, `kineticExpectation_eq`, `kineticExpectation_pos`,
  `kineticExpectation_le_virial_kinetic`, `kineticExpectation_zero_angMom`: Equation (16).
* `linear_ground_b_one_witness`: non-vacuity and strict-positivity witness at `k = 0, l = 0,
  n = 0, b = 1`.

## Source correspondence

* `main.tex` (`arXiv:0911.4256v1`):
  - Equations (10)–(13) and exactness prose: `energyFirst_sq_le_hamiltonianSqExpectation` through
    `integralDiscrepancy_eq_zero_iff_eigenfunction`.
  - Equations (14)–(15): `isMinimalDiscrepancyPoint_of_isLocalMin`,
    `isMinimalSensitivityPoint_of_isLocalMin`.
  - Equation (16): `kineticExpectation_eq` through `kineticExpectation_zero_angMom`.
-/

public section

noncomputable section

namespace Papers.arxiv_0911_4256

open Filter MeasureTheory Set
open scoped Topology

/-! ### Continuity and `L²((0, ∞))` regularity of `H ψ` and `D_{l,n}(b, ·)` -/

section DiscrepancyRegularity

/-- Continuity of `cornellSchrodingerOp l k (trialWave l n a b)` on `(0, ∞)` for `a, b > 0`. -/
theorem continuousOn_cornellSchrodingerOp_trialWave (l n : ℕ) (k : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (cornellSchrodingerOp l k (trialWave l n a b)) (Ioi 0) := by
  have hkin : ContinuousOn (coreKineticOp l (trialWave l n a b)) (Ioi 0) := by
    have hcomp : ContinuousOn
        (fun r : ℝ ↦ trialNormConst l n b * √a * a ^ 2 * coreKineticOp l (trialCore l n b) (a * r))
        (Ioi 0) :=
      ((continuousOn_coreKineticOp_trialCore l n hb).comp
        (continuousOn_const.mul continuousOn_id)
        fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ mul_pos ha hr).const_mul _
    exact hcomp.congr fun r hr ↦ coreKineticOp_trialWave ha hr
  have hpot : ContinuousOn (fun r : ℝ ↦ (-k / r + r) * trialWave l n a b r) (Ioi 0) :=
    ((continuousOn_const.div continuousOn_id fun _ hr ↦ ne_of_gt hr).add continuousOn_id).mul
      (continuousOn_trialWave l n ha hb)
  refine (hkin.add hpot).congr fun r _ ↦ ?_
  simp only [Pi.add_apply, cornellSchrodingerOp_apply, coreKineticOp_apply]
  ring

private lemma reducedWave_eq (l n : ℕ) (k b : ℝ) :
    reducedWave l n k b = trialWave l n (virialScaleParam l n k b) b :=
  funext fun r ↦ reducedWave_def l n k b r

/-- Continuity of `localDiscrepancy l n k b` on `(0, ∞)` for `k ≥ 0`, `b > 0`. -/
theorem continuousOn_localDiscrepancy (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    ContinuousOn (localDiscrepancy l n k b) (Ioi 0) := by
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  have hnum := (continuousOn_cornellSchrodingerOp_trialWave l n k ha₀ hb).div_const
    (energyFirst l n k b)
  have hsub := hnum.sub (continuousOn_trialWave l n ha₀ hb)
  exact hsub.congr fun r _ ↦ by
    simp only [Pi.sub_apply, localDiscrepancy_def, reducedWave_eq]

/-- `localDiscrepancy l n k b` belongs to `L²((0, ∞))` under `0 ≤ k`, `0 < b`, and
`1 < 2 * l + 2 * b`. -/
theorem memLp_localDiscrepancy (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b)
    (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    MemLp (localDiscrepancy l n k b) 2 (volume.restrict (Ioi 0)) := by
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  have hH : MemLp (cornellSchrodingerOp l k (reducedWave l n k b)) 2 (volume.restrict (Ioi 0)) := by
    rw [reducedWave_eq]
    exact memLp_cornellSchrodingerOp_trialWave l n k ha₀ hb hlb
  have hψ : MemLp (reducedWave l n k b) 2 (volume.restrict (Ioi 0)) := by
    rw [reducedWave_eq]
    exact memLp_trialWave l n ha₀ hb
  have hdiv : MemLp (fun r : ℝ ↦
      cornellSchrodingerOp l k (reducedWave l n k b) r / energyFirst l n k b)
      2 (volume.restrict (Ioi 0)) := by
    refine (hH.const_smul (energyFirst l n k b)⁻¹).ae_eq (Eventually.of_forall fun r ↦ ?_)
    simp [div_eq_inv_mul]
  refine (hdiv.sub hψ).ae_eq (Eventually.of_forall fun r ↦ ?_)
  rw [Pi.sub_apply, localDiscrepancy_def]

/-- Canonical `L²((0, ∞))` representative of the local discrepancy `D_{l,n}(b, ·)` from Equation
(12). -/
def localDiscrepancyL2 (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b)
    (hlb : 1 < 2 * (l : ℝ) + 2 * b) : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_localDiscrepancy l n hk hb hlb).toLp (localDiscrepancy l n k b)

theorem coeFn_localDiscrepancyL2 (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b)
    (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    (localDiscrepancyL2 l n hk hb hlb : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      localDiscrepancy l n k b :=
  MemLp.coeFn_toLp _

end DiscrepancyRegularity

/-! ### Equations (10)–(13): variance identity, `|E^(1)| ≤ E^(2)`, and `d = ‖D‖²` -/

section DiscrepancyIdentities

/-- Hilbert-space variance identity on `Ioi 0`: for any scalar `c : ℝ`,
`∫₀^∞ (H ψ⁰ - c ψ⁰)² dr = ⟨ψ⁰ | H² | ψ⁰⟩ - 2 c E^(1) + c²`. -/
theorem integral_sq_cornellSchrodingerOp_sub_mul_reducedWave (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b) (c : ℝ) :
    ∫ r in Ioi (0 : ℝ),
        (cornellSchrodingerOp l k (reducedWave l n k b) r - c * reducedWave l n k b r) ^ 2 =
      hamiltonianSqExpectation l n k b - 2 * c * energyFirst l n k b + c ^ 2 := by
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  have hH_lp : MemLp (cornellSchrodingerOp l k (reducedWave l n k b)) 2
      (volume.restrict (Ioi 0)) := by
    rw [reducedWave_eq]
    exact memLp_cornellSchrodingerOp_trialWave l n k ha₀ hb hlb
  have hH2 : IntegrableOn (fun r : ℝ ↦ cornellSchrodingerOp l k (reducedWave l n k b) r ^ 2)
      (Ioi 0) :=
    (memLp_two_iff_integrable_sq hH_lp.aestronglyMeasurable).mp hH_lp
  have hψH : IntegrableOn
      (fun r : ℝ ↦ reducedWave l n k b r * cornellSchrodingerOp l k (reducedWave l n k b) r)
      (Ioi 0) := by
    rw [reducedWave_eq]
    exact integrableOn_trialWave_cornell l n k ha₀ hb
  have hψ2 : IntegrableOn (fun r : ℝ ↦ reducedWave l n k b r ^ 2) (Ioi 0) := by
    have hψ_lp : MemLp (reducedWave l n k b) 2 (volume.restrict (Ioi 0)) := by
      rw [reducedWave_eq]
      exact memLp_trialWave l n ha₀ hb
    exact (memLp_two_iff_integrable_sq hψ_lp.aestronglyMeasurable).mp hψ_lp
  have hmid := hψH.const_mul (-(2 * c))
  have hsq := hψ2.const_mul (c ^ 2)
  have hcongr : Set.EqOn
      (fun r : ℝ ↦
        (cornellSchrodingerOp l k (reducedWave l n k b) r - c * reducedWave l n k b r) ^ 2)
      (fun r : ℝ ↦
        (cornellSchrodingerOp l k (reducedWave l n k b) r ^ 2 +
          (-(2 * c)) * (reducedWave l n k b r * cornellSchrodingerOp l k (reducedWave l n k b) r)) +
        c ^ 2 * reducedWave l n k b r ^ 2) (Ioi 0) := by
    intro r _
    ring
  have hadd1 := integral_add (hH2.add hmid) hsq
  have hadd2 := integral_add hH2 hmid
  simp only [Pi.add_apply] at hadd1 hadd2
  have hnorm1 : ∫ r in Ioi (0 : ℝ), reducedWave l n k b r ^ 2 = 1 := by
    rw [reducedWave_eq]
    exact integral_sq_trialWave_eq_one l n ha₀ hb
  have hE1 : ∫ r in Ioi (0 : ℝ),
      reducedWave l n k b r * cornellSchrodingerOp l k (reducedWave l n k b) r =
      energyFirst l n k b := by
    rw [energyFirst_def, trialEnergy_def, reducedWave_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hadd1, hadd2,
    integral_const_mul, integral_const_mul, hnorm1, hE1, ← hamiltonianSqExpectation_def]
  ring

/-- Cauchy–Schwarz / Rayleigh–Ritz variance bound `(E^(1)_{l,n}(b))² ≤ ⟨ψ⁰ | H² | ψ⁰⟩`
for `k ≥ 0`, `b > 0`, `1 < 2 l + 2 b`. -/
theorem energyFirst_sq_le_hamiltonianSqExpectation (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    energyFirst l n k b ^ 2 ≤ hamiltonianSqExpectation l n k b := by
  have hid := integral_sq_cornellSchrodingerOp_sub_mul_reducedWave l n hk hb hlb
    (energyFirst l n k b)
  have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ),
      (cornellSchrodingerOp l k (reducedWave l n k b) r -
        energyFirst l n k b * reducedWave l n k b r) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  linarith

/-- Inequality `|E^(1)_{l,n}(b)| ≤ E^(2)_{l,n}(b)` between Equations (9) and (10). -/
theorem abs_energyFirst_le_energySecond (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    |energyFirst l n k b| ≤ energySecond l n k b := by
  rw [energySecond_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (energyFirst_sq_le_hamiltonianSqExpectation l n hk hb hlb)

/-- **Equation (13)**: `∫₀^∞ D_{l,n}(b, r)² dr = d_{l,n}(b)` whenever `k ≥ 0`, `b > 0`,
`1 < 2 l + 2 b`, and `E^(1)_{l,n}(b) ≠ 0`. -/
theorem integral_localDiscrepancy_sq_eq (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b)
    (hE : energyFirst l n k b ≠ 0) :
    ∫ r in Ioi (0 : ℝ), localDiscrepancy l n k b r ^ 2 = integralDiscrepancy l n k b := by
  have hid := integral_sq_cornellSchrodingerOp_sub_mul_reducedWave l n hk hb hlb
    (energyFirst l n k b)
  have hcongr : Set.EqOn (fun r : ℝ ↦ localDiscrepancy l n k b r ^ 2)
      (fun r : ℝ ↦ (energyFirst l n k b ^ 2)⁻¹ *
        (cornellSchrodingerOp l k (reducedWave l n k b) r -
          energyFirst l n k b * reducedWave l n k b r) ^ 2) (Ioi 0) := by
    intro r _
    dsimp only
    rw [localDiscrepancy_def]
    field_simp [hE]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hid,
    integralDiscrepancy_def]
  field_simp [hE]
  ring

/-- `L²((0, ∞))` Hilbert-norm form of Equation (13): `d_{l,n}(b) = ‖D_{l,n}(b)‖²`. -/
theorem norm_localDiscrepancyL2_sq_eq (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b)
    (hE : energyFirst l n k b ≠ 0) :
    ‖localDiscrepancyL2 l n hk hb hlb‖ ^ 2 = integralDiscrepancy l n k b := by
  rw [localDiscrepancyL2, MemLp.norm_toLp_sq]
  simpa [Real.norm_eq_abs, sq_abs] using integral_localDiscrepancy_sq_eq l n hk hb hlb hE

/-- Nonnegativity `0 ≤ d_{l,n}(b)` of the integral discrepancy (Equations (11)–(13)). -/
theorem integralDiscrepancy_nonneg (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b)
    (hE : energyFirst l n k b ≠ 0) :
    0 ≤ integralDiscrepancy l n k b := by
  rw [← integral_localDiscrepancy_sq_eq l n hk hb hlb hE]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _

end DiscrepancyIdentities

/-! ### Exact eigenfunction equivalence (`d = 0 ↔ H ψ⁰ = E^(1) ψ⁰`) and stationarity -/

section ExactEigenfunctionAndStationarity

private lemma eqOn_zero_of_integral_sq_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0)) (hint : IntegrableOn (fun r ↦ f r ^ 2) (Ioi 0))
    (hzero : ∫ r in Ioi (0 : ℝ), f r ^ 2 = 0) :
    ∀ r ∈ Ioi (0 : ℝ), f r = 0 := by
  intro r hr
  by_contra hne
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), f x ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ sq_nonneg _) hint]
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x | 0 < f x ^ 2}) :=
      (hcont.pow 2).isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hmeas : 0 < volume (Ioi (0 : ℝ) ∩ {x | 0 < f x ^ 2}) :=
      hopen.measure_pos volume ⟨r, hr, sq_pos_of_ne_zero hne⟩
    have hsub : Ioi (0 : ℝ) ∩ {x | 0 < f x ^ 2} ⊆ Function.support (fun x ↦ f x ^ 2) ∩ Ioi 0 :=
      fun x ⟨hx, hfx⟩ ↦ ⟨hfx.ne', hx⟩
    exact lt_of_lt_of_le hmeas (measure_mono hsub)
  linarith

/-- Variance equality `⟨ψ⁰ | H² | ψ⁰⟩ = (E^(1))²` holds if and only if `ψ⁰` is an exact
eigenfunction of `cornellSchrodingerOp l k` on `(0, ∞)` with eigenvalue `E^(1)`. -/
theorem hamiltonianSqExpectation_eq_energyFirst_sq_iff (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    hamiltonianSqExpectation l n k b = energyFirst l n k b ^ 2 ↔
      ∀ r ∈ Ioi (0 : ℝ),
        cornellSchrodingerOp l k (reducedWave l n k b) r =
          energyFirst l n k b * reducedWave l n k b r := by
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  let f : ℝ → ℝ := fun r ↦
    cornellSchrodingerOp l k (reducedWave l n k b) r - energyFirst l n k b * reducedWave l n k b r
  have hid := integral_sq_cornellSchrodingerOp_sub_mul_reducedWave l n hk hb hlb
    (energyFirst l n k b)
  constructor
  · intro heq
    have hzero : ∫ r in Ioi (0 : ℝ), f r ^ 2 = 0 := by
      dsimp only [f]
      linarith
    have hcont : ContinuousOn f (Ioi 0) := by
      have h1 : ContinuousOn (cornellSchrodingerOp l k (reducedWave l n k b)) (Ioi 0) := by
        rw [reducedWave_eq]
        exact continuousOn_cornellSchrodingerOp_trialWave l n k ha₀ hb
      have h2 : ContinuousOn (fun r ↦ energyFirst l n k b * reducedWave l n k b r) (Ioi 0) := by
        rw [reducedWave_eq]
        exact (continuousOn_trialWave l n ha₀ hb).const_mul _
      exact h1.sub h2
    have hint : IntegrableOn (fun r ↦ f r ^ 2) (Ioi 0) := by
      have hH_lp : MemLp (cornellSchrodingerOp l k (reducedWave l n k b)) 2
          (volume.restrict (Ioi 0)) := by
        rw [reducedWave_eq]
        exact memLp_cornellSchrodingerOp_trialWave l n k ha₀ hb hlb
      have hψ_lp : MemLp (reducedWave l n k b) 2 (volume.restrict (Ioi 0)) := by
        rw [reducedWave_eq]
        exact memLp_trialWave l n ha₀ hb
      have hf_lp := hH_lp.sub (hψ_lp.const_smul (energyFirst l n k b))
      exact (memLp_two_iff_integrable_sq hf_lp.aestronglyMeasurable).mp hf_lp
    have h0 := eqOn_zero_of_integral_sq_eq_zero hcont hint hzero
    intro r hr
    exact sub_eq_zero.mp (h0 r hr)
  · intro heig
    have hcongr : Set.EqOn (fun r : ℝ ↦ f r ^ 2) (fun _ ↦ 0) (Ioi 0) := fun r hr ↦ by
      dsimp only [f]
      rw [heig r hr, sub_self, zero_pow two_ne_zero]
    have hzero : ∫ r in Ioi (0 : ℝ), f r ^ 2 = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero]
    dsimp only [f] at hzero
    linarith

/-- `E^(2)_{l,n}(b) = |E^(1)_{l,n}(b)|` holds if and only if `ψ⁰` is an exact eigenfunction of
`cornellSchrodingerOp l k` on `(0, ∞)`. -/
theorem energySecond_eq_abs_energyFirst_iff (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    energySecond l n k b = |energyFirst l n k b| ↔
      ∀ r ∈ Ioi (0 : ℝ),
        cornellSchrodingerOp l k (reducedWave l n k b) r =
          energyFirst l n k b * reducedWave l n k b r := by
  rw [← hamiltonianSqExpectation_eq_energyFirst_sq_iff l n hk hb hlb, energySecond_def]
  have hle : energyFirst l n k b ^ 2 ≤ hamiltonianSqExpectation l n k b :=
    energyFirst_sq_le_hamiltonianSqExpectation l n hk hb hlb
  have hH2 : 0 ≤ hamiltonianSqExpectation l n k b := by
    have hsq := sq_nonneg (energyFirst l n k b)
    linarith
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt hH2, sq_abs] at hsq
    exact hsq
  · intro h
    rw [h, Real.sqrt_sq_eq_abs]

/-- **Zero-discrepancy exactness characterization** (lines 131–132 of `arXiv:0911.4256v1`):
`d_{l,n}(b) = 0` holds if and only if `ψ⁰_{l,n}(b)` is an exact eigenfunction of
`cornellSchrodingerOp l k` on `(0, ∞)`. -/
theorem integralDiscrepancy_eq_zero_iff_eigenfunction (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b)
    (hE : energyFirst l n k b ≠ 0) :
    integralDiscrepancy l n k b = 0 ↔
      ∀ r ∈ Ioi (0 : ℝ),
        cornellSchrodingerOp l k (reducedWave l n k b) r =
          energyFirst l n k b * reducedWave l n k b r := by
  rw [← hamiltonianSqExpectation_eq_energyFirst_sq_iff l n hk hb hlb, integralDiscrepancy_def]
  have hE2 : energyFirst l n k b ^ 2 ≠ 0 := pow_ne_zero 2 hE
  constructor
  · intro hd
    have hmul := congrArg (· * energyFirst l n k b ^ 2) (sub_eq_zero.mp hd)
    field_simp [hE2] at hmul
    exact hmul
  · intro heq
    rw [heq, div_self hE2, sub_self]

/-- First-order necessary condition for Equation (14): any differentiable local minimizer `b`
of `d_{l,n}` is a minimal-discrepancy stationary point. -/
theorem isMinimalDiscrepancyPoint_of_isLocalMin {l n : ℕ} {k b : ℝ}
    (hmin : IsLocalMin (integralDiscrepancy l n k) b)
    (hdiff : DifferentiableAt ℝ (integralDiscrepancy l n k) b) :
    IsMinimalDiscrepancyPoint l n k b := by
  rw [isMinimalDiscrepancyPoint_iff]
  exact hmin.hasDerivAt_eq_zero hdiff.hasDerivAt

/-- First-order necessary condition for Equation (15): any differentiable local extremum `b`
of `E^(1)_{l,n}` is a minimal-sensitivity stationary point. -/
theorem isMinimalSensitivityPoint_of_isLocalMin {l n : ℕ} {k b : ℝ}
    (hmin : IsLocalMin (energyFirst l n k) b)
    (hdiff : DifferentiableAt ℝ (energyFirst l n k) b) :
    IsMinimalSensitivityPoint l n k b := by
  rw [isMinimalSensitivityPoint_iff]
  exact hmin.hasDerivAt_eq_zero hdiff.hasDerivAt

end ExactEigenfunctionAndStationarity

/-! ### Equation (16): radial kinetic expectation `⟨v²⟩_{l,n}` and strict discrepancy witness -/

section KineticExpectationAndWitness

/-- Integrability of `(d/dr ψ⁰_{l,n}(b, r))²` on `(0, ∞)` for `k ≥ 0`, `b > 0`. -/
theorem integrableOn_deriv_reducedWave_sq (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ deriv (reducedWave l n k b) r ^ 2) (Ioi 0) := by
  rw [reducedWave_eq]
  exact integrableOn_deriv_trialWave_sq l n (virialScaleParam_pos l n hk hb) hb

/-- Scaling formula for the kinetic expectation `⟨v²⟩_{l,n}` from Equation (16) of
`arXiv:0911.4256v1`. -/
theorem kineticExpectation_eq (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    kineticExpectation l n k b =
      virialScaleParam l n k b ^ 2 * trialNormConst l n b ^ 2 *
        ∫ x in Ioi (0 : ℝ), deriv (trialCore l n b) x ^ 2 := by
  rw [kineticExpectation_def, reducedWave_eq]
  exact integral_deriv_trialWave_sq l n (virialScaleParam_pos l n hk hb)

/-- Exact relation `coreKineticInt = ∫₀^∞ (G')² dx + l(l+1) ∫₀^∞ G² x⁻² dx`, giving the kinetic
expectation bound `⟨v²⟩_{l,n} ≤ a₀(b)² N² coreKineticInt` (with equality at `l = 0`). -/
theorem kineticExpectation_le_virial_kinetic (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) :
    kineticExpectation l n k b ≤
      virialScaleParam l n k b ^ 2 * trialNormConst l n b ^ 2 * coreKineticInt l n b := by
  rw [kineticExpectation_eq l n hk hb, coreKineticInt_eq_integral_deriv_sq l n hb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_deriv_trialCore_sq l n hb)
    ((integrableOn_deriv_trialCore_sq l n hb).add (integrableOn_centrifugal_trialCore_sq l n hb))
    measurableSet_Ioi fun x hx ↦ ?_
  have hxpos : 0 < x := hx
  have hnn : 0 ≤ (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * trialCore l n b x ^ 2 := by positivity
  linarith

/-- For `s`-wave (`l = 0`), `⟨v²⟩_{0,n} = a₀(b)² N² coreKineticInt`. -/
theorem kineticExpectation_zero_angMom (n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    kineticExpectation 0 n k b =
      virialScaleParam 0 n k b ^ 2 * trialNormConst 0 n b ^ 2 * coreKineticInt 0 n b := by
  rw [kineticExpectation_eq 0 n hk hb, coreKineticInt_eq_integral_deriv_sq 0 n hb]
  simp

/-- For the `s`-wave (`l = 0`) pure linear potential (`k = 0`), `E^(1)_{0,n}(b) = 3 ⟨v²⟩_{0,n}`. -/
theorem energyFirst_linear_zero_angMom (n : ℕ) {b : ℝ} (hb : 0 < b) :
    energyFirst 0 n 0 b = 3 * kineticExpectation 0 n 0 b := by
  rw [energyFirst_linear_eq 0 n hb, kineticExpectation_zero_angMom n le_rfl hb]
  ring

/-- Strict positivity `0 < ⟨v²⟩_{l,n}` for all `l, n` and `k ≥ 0`, `b > 0`. -/
theorem kineticExpectation_pos (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    0 < kineticExpectation l n k b := by
  rw [kineticExpectation_eq l n hk hb]
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  have hN : 0 < trialNormConst l n b := trialNormConst_pos l n hb
  have hint_pos : 0 < ∫ x in Ioi (0 : ℝ), deriv (trialCore l n b) x ^ 2 :=
    integral_deriv_trialCore_sq_pos l n hb
  positivity

/-- Concrete domain-authentic non-vacuity and sharpness witness for the linear potential
(`k = 0, l = 0, n = 0, b = 1`): all variational hypotheses hold jointly, `0 < E^(1)`,
`0 < ⟨v²⟩`, the `b = 1` exponential trial state is not an exact eigenfunction of the linear
potential, and consequently `0 < d_{0,0}(1)` and `E^(1) < E^(2)`. -/
theorem linear_ground_b_one_witness :
    0 < energyFirst 0 0 0 1 ∧
      0 < kineticExpectation 0 0 0 1 ∧
      0 < integralDiscrepancy 0 0 0 1 ∧
      energyFirst 0 0 0 1 < energySecond 0 0 0 1 := by
  have hb : (0 : ℝ) < 1 := one_pos
  have hk : (0 : ℝ) ≤ 0 := le_rfl
  have hlb : (1 : ℝ) < 2 * ((0 : ℕ) : ℝ) + 2 * 1 := by norm_num
  have hE_pos : 0 < energyFirst 0 0 0 1 := energyFirst_linear_pos 0 0 hb
  have hK_pos : 0 < kineticExpectation 0 0 0 1 := kineticExpectation_pos 0 0 hk hb
  have hd_nn : 0 ≤ integralDiscrepancy 0 0 0 1 :=
    integralDiscrepancy_nonneg 0 0 hk hb hlb hE_pos.ne'
  have hnot_eig : ¬ ∀ r ∈ Ioi (0 : ℝ),
      cornellSchrodingerOp 0 0 (reducedWave 0 0 0 1) r =
        energyFirst 0 0 0 1 * reducedWave 0 0 0 1 r := by
    intro heig
    set a₀ := virialScaleParam 0 0 0 1
    have ha₀ : 0 < a₀ := virialScaleParam_pos 0 0 hk hb
    have hcore_eq : trialCore 0 0 1 = fun x : ℝ ↦ x * Real.exp (-x) := by
      funext x
      rw [trialCore_def]
      simp [Real.rpow_one]
    have hd1 : deriv (trialCore 0 0 1) = fun x : ℝ ↦ (1 - x) * Real.exp (-x) := by
      rw [hcore_eq]
      funext x
      exact (((hasDerivAt_id x).mul ((hasDerivAt_neg x).exp)).congr_deriv
        (by simp only [id_eq]; ring)).deriv
    have hd2 : ∀ x : ℝ, deriv (deriv (trialCore 0 0 1)) x = (x - 2) * Real.exp (-x) := by
      intro x
      rw [hd1]
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact ((hlin.mul ((hasDerivAt_neg x).exp)).congr_deriv (by ring)).deriv
    have hwave_pos : ∀ {r : ℝ}, 0 < r → 0 < reducedWave 0 0 0 1 r := by
      intro r hr
      rw [reducedWave_def, trialWave_def, hcore_eq]
      have hN : 0 < trialNormConst 0 0 1 := trialNormConst_pos 0 0 hb
      have hsq : 0 < √a₀ := Real.sqrt_pos.mpr ha₀
      have har : 0 < a₀ * r := mul_pos ha₀ hr
      have hexp : 0 < Real.exp (-(a₀ * r)) := Real.exp_pos _
      positivity
    have heval : ∀ {r : ℝ}, 0 < r →
        2 * a₀ / r - a₀ ^ 2 + r = energyFirst 0 0 0 1 := by
      intro r hr
      have hEq := heig r hr
      rw [reducedWave_eq, cornellSchrodingerOp_apply] at hEq
      simp only [Nat.cast_zero, zero_add, zero_mul, zero_div, neg_zero] at hEq
      have hcore : coreKineticOp 0 (trialCore 0 0 1) (a₀ * r) =
          (2 - a₀ * r) * Real.exp (-(a₀ * r)) := by
        rw [coreKineticOp_apply, hd2 (a₀ * r)]
        simp only [Nat.cast_zero, zero_add, zero_mul, zero_div, add_zero]
        ring
      have hK := coreKineticOp_trialWave (l := 0) (n := 0) (b := 1) ha₀ hr
      rw [coreKineticOp_apply, hcore] at hK
      have hdd : -deriv (deriv (trialWave 0 0 a₀ 1)) r =
          trialNormConst 0 0 1 * √a₀ * a₀ ^ 2 * ((2 - a₀ * r) * Real.exp (-(a₀ * r))) := by
        simpa only [Nat.cast_zero, zero_add, zero_mul, zero_div, add_zero] using hK
      have hwave_eq : trialWave 0 0 a₀ 1 r =
          trialNormConst 0 0 1 * √a₀ * (a₀ * r * Real.exp (-(a₀ * r))) := by
        rw [trialWave_def, hcore_eq]
      have hr0 : r ≠ 0 := hr.ne'
      have ha₀0 : a₀ ≠ 0 := ha₀.ne'
      have hLHS :
          trialNormConst 0 0 1 * √a₀ * a₀ ^ 2 * ((2 - a₀ * r) * Real.exp (-(a₀ * r))) +
            r * (trialNormConst 0 0 1 * √a₀ * (a₀ * r * Real.exp (-(a₀ * r)))) =
            (2 * a₀ / r - a₀ ^ 2 + r) *
              (trialNormConst 0 0 1 * √a₀ * (a₀ * r * Real.exp (-(a₀ * r)))) := by
        field_simp [hr0, ha₀0]
      rw [hdd, hwave_eq, hLHS, ← hwave_eq, ← reducedWave_def] at hEq
      exact mul_right_cancel₀ (hwave_pos hr).ne' hEq
    have h1 := heval (by norm_num : (0 : ℝ) < 1)
    have h2 := heval (by norm_num : (0 : ℝ) < 2)
    have h4 := heval (by norm_num : (0 : ℝ) < 4)
    linarith
  have hd_pos : 0 < integralDiscrepancy 0 0 0 1 := by
    refine lt_of_le_of_ne hd_nn ?_
    intro hd0
    exact hnot_eig ((integralDiscrepancy_eq_zero_iff_eigenfunction 0 0 hk hb hlb hE_pos.ne').mp
      hd0.symm)
  have hE12 : energyFirst 0 0 0 1 < energySecond 0 0 0 1 := by
    have hle := abs_energyFirst_le_energySecond 0 0 hk hb hlb
    rw [abs_of_pos hE_pos] at hle
    refine lt_of_le_of_ne hle ?_
    intro heq
    rw [← abs_of_pos hE_pos] at heq
    exact hnot_eig ((energySecond_eq_abs_energyFirst_iff 0 0 hk hb hlb).mp heq.symm)
  exact ⟨hE_pos, hK_pos, hd_pos, hE12⟩

end KineticExpectationAndWitness

end Papers.arxiv_0911_4256

