module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Kudryashov, V. I. Reshetnyak,
   "Improved variational approach for the Cornell potential", arXiv:0911.4256 (v1),
   https://arxiv.org/abs/0911.4256v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0911_4256.TrialSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Virial Condition, Cardano Reduction, and Variational Minimization in `a`

Formalizes the scaling reductions for the Cornell trial energy `trialEnergy l n k a b` and
virial expectation `virialExpectation l n k a b`, the equivalence between the virial condition (5),
the cubic equation (6), and the explicit Cardano root `a₀(b) = virialScaleParam l n k b` (7), the
equivalence with the usual variational condition `∂_a ⟨ψ | H | ψ⟩ = 0` (8), strict global
minimization in the scale parameter `a ∈ (0, ∞)`, and strict positivity for the linear potential
(`k = 0`).

## Main declarations

* `integrableOn_trialWave_cornell`, `trialEnergy_eq`, `integrableOn_trialWave_virial`,
  `virialExpectation_eq`: integrability and exact `a`-scaling formulas.
* `virialExpectation_eq_zero_iff_cubic`, `virialScaleParam_pos`, `virialScaleParam_cubic`,
  `virialExpectation_eq_zero_iff_eq_virialScaleParam`, `virialExpectation_virialScaleParam_eq_zero`,
  `existsUnique_virialExpectation_eq_zero`: Equations (5)–(7) virial-to-Cardano equivalence.
* `hasDerivAt_trialEnergy`, `deriv_trialEnergy_eq`, `deriv_trialEnergy_eq_zero_iff_virial`,
  `deriv_trialEnergy_eq_zero_iff_eq_virialScaleParam`: Equation (8) variational derivative identity.
* `trialEnergy_sub_energyFirst_eq`, `energyFirst_le_trialEnergy`, `energyFirst_lt_trialEnergy`:
  strict global minimization of `trialEnergy` in `a` at `a₀(b)`.
* `energyFirst_eq_virial_decomp`, `virialScaleParam_zero`, `trialEnergy_linear_pos`,
  `energyFirst_linear_pos`, `energyFirst_linear_eq`: virial energy identities and `k = 0`
  positivity.

## Source correspondence

* `main.tex` (`arXiv:0911.4256v1`):
  - Equations (5)–(7): `virialExpectation_eq_zero_iff_cubic` through
    `existsUnique_virialExpectation_eq_zero`.
  - Equation (8): `hasDerivAt_trialEnergy`, `deriv_trialEnergy_eq_zero_iff_virial`,
    `energyFirst_lt_trialEnergy`.
  - Equation (9) and Table 1 (`k = 0`): `energyFirst_eq_virial_decomp` through
    `energyFirst_linear_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_0911_4256

open Filter MeasureTheory Set
open scoped Topology

/-! ### Integrability and `a`-scaling of `trialEnergy` and `virialExpectation` -/

section ScalingExpectations

/-- Integrability of `ψ * H ψ` on `(0, ∞)` for `a > 0`, `b > 0`. -/
theorem integrableOn_trialWave_cornell (l n : ℕ) (k : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun r : ℝ ↦ trialWave l n a b r * cornellSchrodingerOp l k (trialWave l n a b) r)
      (Ioi 0) := by
  have hkin := integrableOn_trialWave_kinetic l n ha hb
  have hinv := (integrableOn_trialWave_invRadius l n ha hb).const_mul (-k)
  have hlin := integrableOn_trialWave_linRadius l n ha hb
  refine ((hkin.add hinv).add hlin).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, cornellSchrodingerOp_apply, coreKineticOp_apply]
  ring

/-- Exact `a`-scaling formula for the trial energy expectation `⟨ψ_{l,n}(a, b) | H | ψ_{l,n}(a, b)⟩`
on `(0, ∞)`. -/
theorem trialEnergy_eq (l n : ℕ) (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    trialEnergy l n k a b =
      trialNormConst l n b ^ 2 *
        (a ^ 2 * coreKineticInt l n b - k * a * coreInvMoment l n b +
          a⁻¹ * coreLinMoment l n b) := by
  have hkin := integrableOn_trialWave_kinetic l n ha hb
  have hinv := (integrableOn_trialWave_invRadius l n ha hb).const_mul (-k)
  have hlin := integrableOn_trialWave_linRadius l n ha hb
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ trialWave l n a b r * cornellSchrodingerOp l k (trialWave l n a b) r)
      (fun r : ℝ ↦
        (trialWave l n a b r * coreKineticOp l (trialWave l n a b) r +
          (-k) * (trialWave l n a b r ^ 2 * r⁻¹)) +
        trialWave l n a b r ^ 2 * r) (Ioi 0) := by
    intro r _
    simp only [cornellSchrodingerOp_apply, coreKineticOp_apply]
    ring
  have hadd1 := integral_add (hkin.add hinv) hlin
  have hadd2 := integral_add hkin hinv
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [trialEnergy_def, setIntegral_congr_fun measurableSet_Ioi hcongr, hadd1, hadd2,
    integral_const_mul, integral_trialWave_kinetic l n ha, integral_trialWave_invRadius l n ha,
    integral_trialWave_linRadius l n ha]
  ring

/-- Integrability of `ψ * virialOp ψ` on `(0, ∞)` for `a > 0`, `b > 0`. -/
theorem integrableOn_trialWave_virial (l n : ℕ) (k : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun r : ℝ ↦ trialWave l n a b r * virialOp l k (trialWave l n a b) r) (Ioi 0) := by
  have hkin := integrableOn_trialWave_kinetic l n ha hb
  have hinv := (integrableOn_trialWave_invRadius l n ha hb).const_mul (-(1 / 2 : ℝ) * k)
  have hlin := (integrableOn_trialWave_linRadius l n ha hb).const_mul (-(1 / 2 : ℝ))
  refine ((hkin.add hinv).add hlin).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, virialOp_apply, coreKineticOp_apply]
  ring

/-- Exact `a`-scaling formula for the virial expectation from Equation (5) of
`arXiv:0911.4256v1`. -/
theorem virialExpectation_eq (l n : ℕ) (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    virialExpectation l n k a b =
      trialNormConst l n b ^ 2 *
        (a ^ 2 * coreKineticInt l n b - (1 / 2 : ℝ) * k * a * coreInvMoment l n b -
          (1 / 2 : ℝ) * a⁻¹ * coreLinMoment l n b) := by
  have hkin := integrableOn_trialWave_kinetic l n ha hb
  have hinv := (integrableOn_trialWave_invRadius l n ha hb).const_mul (-(1 / 2 : ℝ) * k)
  have hlin := (integrableOn_trialWave_linRadius l n ha hb).const_mul (-(1 / 2 : ℝ))
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ trialWave l n a b r * virialOp l k (trialWave l n a b) r)
      (fun r : ℝ ↦
        (trialWave l n a b r * coreKineticOp l (trialWave l n a b) r +
          (-(1 / 2 : ℝ) * k) * (trialWave l n a b r ^ 2 * r⁻¹)) +
        (-(1 / 2 : ℝ)) * (trialWave l n a b r ^ 2 * r)) (Ioi 0) := by
    intro r _
    simp only [virialOp_apply, coreKineticOp_apply]
    ring
  have hadd1 := integral_add (hkin.add hinv) hlin
  have hadd2 := integral_add hkin hinv
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [virialExpectation_def, setIntegral_congr_fun measurableSet_Ioi hcongr, hadd1, hadd2,
    integral_const_mul, integral_const_mul, integral_trialWave_kinetic l n ha,
    integral_trialWave_invRadius l n ha, integral_trialWave_linRadius l n ha]
  ring

end ScalingExpectations

/-! ### Equations (5)–(7): virial condition, cubic reduction, and Cardano uniqueness -/

section VirialCubic

/-- Equivalence between the virial condition (5) and the cubic equation (6)
`a³ = k u₂(b) a² + u₃(b)` for `a > 0`, `b > 0`. -/
theorem virialExpectation_eq_zero_iff_cubic (l n : ℕ) (k : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    virialExpectation l n k a b = 0 ↔ a ^ 3 = (k * u2 l n b) * a ^ 2 + u3 l n b := by
  have hN : trialNormConst l n b ≠ 0 := (trialNormConst_pos l n hb).ne'
  have hT : coreKineticInt l n b ≠ 0 := (coreKineticInt_pos l n hb).ne'
  have ha0 : a ≠ 0 := ha.ne'
  rw [virialExpectation_eq l n k ha hb, mul_eq_zero, or_iff_right (pow_ne_zero 2 hN),
    u2_def, u3_def]
  constructor <;> intro h
  · have hmul := congrArg (fun x : ℝ ↦ a / coreKineticInt l n b * x) h
    simp only [mul_zero] at hmul
    have hid : a / coreKineticInt l n b *
        (a ^ 2 * coreKineticInt l n b - (1 / 2 : ℝ) * k * a * coreInvMoment l n b -
          (1 / 2 : ℝ) * a⁻¹ * coreLinMoment l n b) =
        a ^ 3 - (k * (coreInvMoment l n b / (2 * coreKineticInt l n b)) * a ^ 2 +
          coreLinMoment l n b / (2 * coreKineticInt l n b)) := by
      field_simp [hT, ha0]
      ring
    linarith
  · have hmul := congrArg (fun x : ℝ ↦ coreKineticInt l n b / a * x)
      (sub_eq_zero.mpr h)
    simp only [mul_zero] at hmul
    have hid : coreKineticInt l n b / a *
        (a ^ 3 - (k * (coreInvMoment l n b / (2 * coreKineticInt l n b)) * a ^ 2 +
          coreLinMoment l n b / (2 * coreKineticInt l n b))) =
        a ^ 2 * coreKineticInt l n b - (1 / 2 : ℝ) * k * a * coreInvMoment l n b -
          (1 / 2 : ℝ) * a⁻¹ * coreLinMoment l n b := by
      field_simp [hT, ha0]
      ring
    linarith

/-- Strict positivity `0 < a₀(b)` of the Cardano virial scale parameter for `k ≥ 0`, `b > 0`. -/
theorem virialScaleParam_pos (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    0 < virialScaleParam l n k b := by
  rw [virialScaleParam_def]
  exact virialCubicRoot_pos (mul_nonneg hk (u2_pos l n hb).le) (u3_pos l n hb)

/-- The Cardano parameter `a₀(b)` satisfies the virial cubic equation (6) for `k ≥ 0`, `b > 0`. -/
theorem virialScaleParam_cubic (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    virialScaleParam l n k b ^ 3 =
      (k * u2 l n b) * virialScaleParam l n k b ^ 2 + u3 l n b := by
  rw [virialScaleParam_def]
  exact virialCubicRoot_cubic (mul_nonneg hk (u2_pos l n hb).le) (u3_pos l n hb).le

/-- Characterization of the virial condition (5) on `a ∈ (0, ∞)` by Cardano's formula (7) for
`k ≥ 0`, `b > 0`. -/
theorem virialExpectation_eq_zero_iff_eq_virialScaleParam (l n : ℕ) {k a b : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) :
    virialExpectation l n k a b = 0 ↔ a = virialScaleParam l n k b := by
  rw [virialExpectation_eq_zero_iff_cubic l n k ha hb, virialScaleParam_def]
  exact cubic_eq_iff_eq_virialCubicRoot (mul_nonneg hk (u2_pos l n hb).le) (u3_pos l n hb)

/-- The reduced wavefunction at `a = a₀(b)` satisfies the virial theorem (5). -/
theorem virialExpectation_virialScaleParam_eq_zero (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) :
    virialExpectation l n k (virialScaleParam l n k b) b = 0 :=
  (virialExpectation_eq_zero_iff_eq_virialScaleParam l n hk
    (virialScaleParam_pos l n hk hb) hb).mpr rfl

/-- Existence and uniqueness of the positive scale parameter `a > 0` satisfying the virial
condition (5) for `k ≥ 0`, `b > 0`. -/
theorem existsUnique_virialExpectation_eq_zero (l n : ℕ) {k b : ℝ}
    (hk : 0 ≤ k) (hb : 0 < b) :
    ∃! a : ℝ, 0 < a ∧ virialExpectation l n k a b = 0 :=
  ⟨virialScaleParam l n k b,
    ⟨virialScaleParam_pos l n hk hb, virialExpectation_virialScaleParam_eq_zero l n hk hb⟩,
    fun _ ⟨ha, hv⟩ ↦ (virialExpectation_eq_zero_iff_eq_virialScaleParam l n hk ha hb).mp hv⟩

end VirialCubic

/-! ### Equation (8): `∂_a E = 0 ↔ virial = 0` and strict global minimization in `a` -/

section EnergyVariational

/-- Exact `a`-derivative of the trial energy `⟨ψ_{l,n}(a, b) | H | ψ_{l,n}(a, b)⟩` on `(0, ∞)`:
`∂_a E(a, b) = (2 / a) * virialExpectation l n k a b`. -/
theorem hasDerivAt_trialEnergy (l n : ℕ) (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun t : ℝ ↦ trialEnergy l n k t b)
      (2 / a * virialExpectation l n k a b) a := by
  let g : ℝ → ℝ := fun t ↦
    trialNormConst l n b ^ 2 *
      (t ^ 2 * coreKineticInt l n b - k * t * coreInvMoment l n b +
        t⁻¹ * coreLinMoment l n b)
  have hev : (fun t : ℝ ↦ trialEnergy l n k t b) =ᶠ[𝓝 a] g := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
    exact trialEnergy_eq l n k ht hb
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * coreKineticInt l n b)
      (2 * a * coreKineticInt l n b) a :=
    ((hasDerivAt_pow 2 a).mul_const _).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun t : ℝ ↦ k * t * coreInvMoment l n b)
      (k * coreInvMoment l n b) a := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (k * coreInvMoment l n b) * t)
        (k * coreInvMoment l n b) a := by
      simpa using (hasDerivAt_id a).const_mul (k * coreInvMoment l n b)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    ring
  have hd3 : HasDerivAt (fun t : ℝ ↦ t⁻¹ * coreLinMoment l n b)
      (-(a ^ 2)⁻¹ * coreLinMoment l n b) a :=
    (hasDerivAt_inv ha.ne').mul_const _
  have hg : HasDerivAt g
      (trialNormConst l n b ^ 2 *
        (2 * a * coreKineticInt l n b - k * coreInvMoment l n b +
          -(a ^ 2)⁻¹ * coreLinMoment l n b)) a :=
    ((hd1.fun_sub hd2).fun_add hd3).const_mul (trialNormConst l n b ^ 2)
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [virialExpectation_eq l n k ha hb]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- Formula `deriv (fun t ↦ trialEnergy l n k t b) a = (2 / a) * virialExpectation l n k a b`
for `a > 0`, `b > 0`. -/
theorem deriv_trialEnergy_eq (l n : ℕ) (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun t : ℝ ↦ trialEnergy l n k t b) a =
      2 / a * virialExpectation l n k a b :=
  (hasDerivAt_trialEnergy l n k ha hb).deriv

/-- Equivalence between `∂_a ⟨ψ | H | ψ⟩ = 0` (Equation (8)) and the virial theorem (5) for
`a > 0`, `b > 0`. -/
theorem deriv_trialEnergy_eq_zero_iff_virial (l n : ℕ) (k : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    deriv (fun t : ℝ ↦ trialEnergy l n k t b) a = 0 ↔ virialExpectation l n k a b = 0 := by
  rw [deriv_trialEnergy_eq l n k ha hb, mul_eq_zero, or_iff_right (div_pos two_pos ha).ne']

/-- For `k ≥ 0`, `a > 0`, `b > 0`, `∂_a ⟨ψ | H | ψ⟩ = 0` holds if and only if
`a = virialScaleParam l n k b`. -/
theorem deriv_trialEnergy_eq_zero_iff_eq_virialScaleParam (l n : ℕ) {k a b : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) :
    deriv (fun t : ℝ ↦ trialEnergy l n k t b) a = 0 ↔ a = virialScaleParam l n k b :=
  (deriv_trialEnergy_eq_zero_iff_virial l n k ha hb).trans
    (virialExpectation_eq_zero_iff_eq_virialScaleParam l n hk ha hb)

/-- Exact positive-definite difference formula comparing `trialEnergy` at any `a > 0` to
`energyFirst` at `a₀(b)`:
`E(a, b) - E^(1)(b) = N² (a - a₀)² (I_T + I₃ / (a a₀²))`. -/
theorem trialEnergy_sub_energyFirst_eq (l n : ℕ) {k a b : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) :
    trialEnergy l n k a b - energyFirst l n k b =
      trialNormConst l n b ^ 2 * (a - virialScaleParam l n k b) ^ 2 *
        (coreKineticInt l n b + coreLinMoment l n b / (a * virialScaleParam l n k b ^ 2)) := by
  set a₀ := virialScaleParam l n k b
  have ha₀ : 0 < a₀ := virialScaleParam_pos l n hk hb
  have hv : virialExpectation l n k a₀ b = 0 :=
    virialExpectation_virialScaleParam_eq_zero l n hk hb
  have hN : trialNormConst l n b ≠ 0 := (trialNormConst_pos l n hb).ne'
  rw [virialExpectation_eq l n k ha₀ hb, mul_eq_zero, or_iff_right (pow_ne_zero 2 hN)] at hv
  have hinv_k : k * coreInvMoment l n b =
      2 * a₀ * coreKineticInt l n b - a₀ ^ (-2 : ℤ) * coreLinMoment l n b := by
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have hmul := congrArg (fun x : ℝ ↦ 2 / a₀ * x) hv
    simp only [mul_zero] at hmul
    rw [zpow_neg, zpow_two]
    field_simp [ha₀_ne] at hmul ⊢
    linarith
  rw [energyFirst_def, trialEnergy_eq l n k ha hb, trialEnergy_eq l n k ha₀ hb]
  have ha_ne : a ≠ 0 := ha.ne'
  have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
  have hsub :
      trialNormConst l n b ^ 2 *
          (a ^ 2 * coreKineticInt l n b - k * a * coreInvMoment l n b +
            a⁻¹ * coreLinMoment l n b) -
        trialNormConst l n b ^ 2 *
          (a₀ ^ 2 * coreKineticInt l n b - k * a₀ * coreInvMoment l n b +
            a₀⁻¹ * coreLinMoment l n b) =
        trialNormConst l n b ^ 2 *
          ((a ^ 2 - a₀ ^ 2) * coreKineticInt l n b -
            (a - a₀) * (k * coreInvMoment l n b) +
            (a⁻¹ - a₀⁻¹) * coreLinMoment l n b) := by
    ring
  rw [hsub, hinv_k, zpow_neg, zpow_two]
  field_simp [ha_ne, ha₀_ne]
  ring

/-- Global variational optimality in `a`: `energyFirst l n k b ≤ trialEnergy l n k a b` for all
`a > 0` (`k ≥ 0`, `b > 0`). -/
theorem energyFirst_le_trialEnergy (l n : ℕ) {k a b : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) :
    energyFirst l n k b ≤ trialEnergy l n k a b := by
  have hdiff := trialEnergy_sub_energyFirst_eq l n hk ha hb
  have hN : 0 ≤ trialNormConst l n b ^ 2 := sq_nonneg _
  have hsq : 0 ≤ (a - virialScaleParam l n k b) ^ 2 := sq_nonneg _
  have hT : 0 < coreKineticInt l n b := coreKineticInt_pos l n hb
  have hL : 0 < coreLinMoment l n b := coreLinMoment_pos l n hb
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  have hpos : 0 ≤ trialNormConst l n b ^ 2 * (a - virialScaleParam l n k b) ^ 2 *
      (coreKineticInt l n b + coreLinMoment l n b / (a * virialScaleParam l n k b ^ 2)) := by
    positivity
  linarith

/-- Strict global minimization in `a`: `energyFirst l n k b < trialEnergy l n k a b` whenever
`a > 0` and `a ≠ a₀(b)`. -/
theorem energyFirst_lt_trialEnergy (l n : ℕ) {k a b : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ virialScaleParam l n k b) :
    energyFirst l n k b < trialEnergy l n k a b := by
  have hdiff := trialEnergy_sub_energyFirst_eq l n hk ha hb
  have hN : 0 < trialNormConst l n b ^ 2 := sq_pos_of_pos (trialNormConst_pos l n hb)
  have hsq : 0 < (a - virialScaleParam l n k b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hT : 0 < coreKineticInt l n b := coreKineticInt_pos l n hb
  have hL : 0 < coreLinMoment l n b := coreLinMoment_pos l n hb
  have ha₀ : 0 < virialScaleParam l n k b := virialScaleParam_pos l n hk hb
  have hpos : 0 < trialNormConst l n b ^ 2 * (a - virialScaleParam l n k b) ^ 2 *
      (coreKineticInt l n b + coreLinMoment l n b / (a * virialScaleParam l n k b ^ 2)) := by
    positivity
  linarith

end EnergyVariational

/-! ### Virial energy decomposition and linear potential (`k = 0`) positivity -/

section LinearPotential

/-- Virial-reduced energy formula for `E^(1)_{l,n}(b)` eliminating the kinetic term via
Equation (5). -/
theorem energyFirst_eq_virial_decomp (l n : ℕ) {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) :
    energyFirst l n k b =
      trialNormConst l n b ^ 2 *
        ((3 / 2 : ℝ) * (virialScaleParam l n k b)⁻¹ * coreLinMoment l n b -
          (1 / 2 : ℝ) * k * virialScaleParam l n k b * coreInvMoment l n b) := by
  set a₀ := virialScaleParam l n k b
  have ha₀ : 0 < a₀ := virialScaleParam_pos l n hk hb
  have hv := virialExpectation_virialScaleParam_eq_zero l n hk hb
  have hN : trialNormConst l n b ≠ 0 := (trialNormConst_pos l n hb).ne'
  rw [virialExpectation_eq l n k ha₀ hb, mul_eq_zero, or_iff_right (pow_ne_zero 2 hN)] at hv
  rw [energyFirst_def, trialEnergy_eq l n k ha₀ hb]
  congr 1
  linarith

/-- Explicit cube-root formula `a₀(b) = u₃(b)^(1/3)` for the pure linear potential (`k = 0`). -/
theorem virialScaleParam_zero (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    virialScaleParam l n 0 b = u3 l n b ^ ((1 : ℝ) / 3) := by
  have hu3 : 0 ≤ u3 l n b := (u3_pos l n hb).le
  rw [virialScaleParam_def, zero_mul, virialCubicRoot_def]
  have hsq : √(0 ^ 3 * u3 l n b / 27 + u3 l n b ^ 2 / 4) = u3 l n b / 2 := by
    rw [show (0 : ℝ) ^ 3 * u3 l n b / 27 + u3 l n b ^ 2 / 4 = (u3 l n b / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsq]
  have h1 : (0 : ℝ) ^ 3 / 27 + u3 l n b / 2 + u3 l n b / 2 = u3 l n b := by ring
  have h2 : (0 : ℝ) ^ 3 / 27 + u3 l n b / 2 - u3 l n b / 2 = 0 := by ring
  rw [h1, h2, Real.zero_rpow (by norm_num)]
  ring

/-- Strict positivity of `trialEnergy` for the pure linear potential (`k = 0`) for all
`a, b > 0`. -/
theorem trialEnergy_linear_pos (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < trialEnergy l n 0 a b := by
  rw [trialEnergy_eq l n 0 ha hb]
  have hN : 0 < trialNormConst l n b ^ 2 := sq_pos_of_pos (trialNormConst_pos l n hb)
  have hT : 0 < coreKineticInt l n b := coreKineticInt_pos l n hb
  have hL : 0 < coreLinMoment l n b := coreLinMoment_pos l n hb
  have hcomb : 0 < a ^ 2 * coreKineticInt l n b - 0 * a * coreInvMoment l n b +
      a⁻¹ * coreLinMoment l n b := by
    have h1 : 0 < a ^ 2 * coreKineticInt l n b := by positivity
    have h2 : 0 < a⁻¹ * coreLinMoment l n b := by positivity
    linarith
  exact mul_pos hN hcomb

/-- Exact virial energy identity for the linear potential (`k = 0`):
`E^(1)_{l,n}(b) = 3 * N² * a₀(b)² * coreKineticInt`. -/
theorem energyFirst_linear_eq (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    energyFirst l n 0 b =
      3 * trialNormConst l n b ^ 2 * virialScaleParam l n 0 b ^ 2 * coreKineticInt l n b := by
  have ha₀ : 0 < virialScaleParam l n 0 b := virialScaleParam_pos l n le_rfl hb
  have hcub := virialScaleParam_cubic l n (k := 0) le_rfl hb
  rw [zero_mul, zero_mul, zero_add, u3_def] at hcub
  have hT : coreKineticInt l n b ≠ 0 := (coreKineticInt_pos l n hb).ne'
  have ha₀_ne : virialScaleParam l n 0 b ≠ 0 := ha₀.ne'
  have hlin : (virialScaleParam l n 0 b)⁻¹ * coreLinMoment l n b =
      2 * virialScaleParam l n 0 b ^ 2 * coreKineticInt l n b := by
    have hmul := congrArg (fun x : ℝ ↦ 2 * coreKineticInt l n b / virialScaleParam l n 0 b * x)
      hcub
    field_simp [hT, ha₀_ne] at hmul ⊢
    linarith
  rw [energyFirst_def, trialEnergy_eq l n 0 ha₀ hb, zero_mul, zero_mul, sub_zero, hlin]
  ring

/-- Strict positivity `0 < E^(1)_{l,n}(b)` for the linear potential (`k = 0`, Table 1). -/
theorem energyFirst_linear_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < energyFirst l n 0 b := by
  rw [energyFirst_def]
  exact trialEnergy_linear_pos l n (virialScaleParam_pos l n le_rfl hb) hb

end LinearPotential

end Papers.arxiv_0911_4256
