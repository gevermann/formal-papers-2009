module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Support
import Papers.arxiv_0908_3416.NonStationaryPhase
import Papers.arxiv_0908_3416.TaylorBounds
import Papers.arxiv_0908_3416.TaylorResiduals

/-!
# Discretization Error Analysis for Gaussian Beam Superposition

Formalization of Section 4.2 (Discretization error) of Motamed and Runborg (2010), establishing the
central-ray coordinate shift identities for $\tilde{A}_{k,q-2k}$ and $\tilde{\phi}_q$, the
uniform amplitude and exponential phase derivative estimates (`aux_k`), and the main spectral-order
discretization error bound $O((h/\eta)^p)$ (`th_e2`).

## Main declarations

* `Papers.«arxiv-0908.3416».ATildeTerm_m_shift_eq`,
  `Papers.«arxiv-0908.3416».phiTilde_m_shift_eq`:
  exact polynomial expansions along $s = m(x + h)$ in powers of $h$.
* `Papers.«arxiv-0908.3416».aux_k`:
  uniform bounds on $\frac{d^\ell}{dz^\ell} \tilde{A}_q(x, m(x + \eta z))$ and Gaussian decay
  bounds on $\frac{d^\ell}{dz^\ell} e^{i \omega \tilde{\phi}_q(x, m(x + \eta z))}$ for
  $0 \le \ell \le p$ on $|z| \le \alpha / \eta$.
* `Papers.«arxiv-0908.3416».th_e2`:
  main discretization error theorem $\|E^D(x)\| \le C (h / \eta(x))^p$ via Poisson summation,
  change of variables $s = m(x + \eta z)$, `aux_k`, and the non-stationary phase lemma `lem3`.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.2):
  * Lemma 3 (Eqs. (41)–(42)): `aux_k`.
  * Eqs. (40) and (23): `th_e2`.
-/

public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Nat Real Topology

/-! ### 1. Shift Identities and Elementary Derivative Helpers -/

section ShiftIdentities

/-- Expansion of `ATildeTerm Ak X qa x (m (x + h))` in powers of `h` with coefficients `aTilde`. -/
theorem ATildeTerm_m_shift_eq (Ak : ℝ × ℝ → ℂ) {X m : ℝ → ℝ}
    (hm_inv : ∀ u : ℝ, X (m u) = u) (qa : ℕ) (x h : ℝ) :
    ATildeTerm Ak X qa x (m (x + h)) =
      ∑ j ∈ Finset.range (qa + 1), aTilde Ak m j (x + h) * (h : ℂ) ^ j := by
  rw [ATildeTerm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hm_inv (x + h), aTilde_def]
  have hsub : ((x - (x + h) : ℝ) : ℂ) ^ j = (-1 : ℂ) ^ j * (h : ℂ) ^ j := by
    rw [show x - (x + h) = (-1 : ℝ) * h by ring]
    push_cast
    rw [mul_pow]
  rw [hsub]
  ring

/-- Expansion of `phiTilde ϕ X q x (m (x + h))` in powers of `h` with coefficients `pTilde`. -/
theorem phiTilde_m_shift_eq (ϕ : ℝ × ℝ → ℂ) {X m : ℝ → ℝ}
    (hm_inv : ∀ u : ℝ, X (m u) = u) (q : ℕ) (x h : ℝ) :
    phiTilde ϕ X q x (m (x + h)) =
      ∑ j ∈ Finset.range (q + 3), pTilde ϕ m j (x + h) * (h : ℂ) ^ j := by
  rw [phiTilde_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hm_inv (x + h), pTilde_def]
  have hsub : ((x - (x + h) : ℝ) : ℂ) ^ j = (-1 : ℂ) ^ j * (h : ℂ) ^ j := by
    rw [show x - (x + h) = (-1 : ℝ) * h by ring]
    push_cast
    rw [mul_pow]
  rw [hsub]
  ring

private lemma contDiff_deriv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    ContDiff ℝ (k : ℕ) (deriv f) := by
  have hf' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
  exact hf'.deriv'

private lemma beamWidth_le_eta_max {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {c₂ c₀φ ω x : ℝ}
    (hc2 : 0 < c₂) (hc0 : 0 < c₀φ) (hω : c₂ ≤ ω) (him : c₀φ ≤ imPhiXX ϕ m x) :
    beamWidth ϕ m ω x ≤ (c₂ * c₀φ) ^ (-(1 / 2 : ℝ)) := by
  rw [beamWidth_def]
  have hlo : c₂ * c₀φ ≤ ω * imPhiXX ϕ m x :=
    mul_le_mul hω him hc0.le (hc2.trans_le hω).le
  calc (Real.sqrt (ω * imPhiXX ϕ m x))⁻¹
      ≤ (Real.sqrt (c₂ * c₀φ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc2 hc0)) (Real.sqrt_le_sqrt hlo)
    _ = (c₂ * c₀φ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos hc2 hc0).le]

private lemma iteratedDeriv_comp_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {g : ℝ → F} (hg : ContDiff ℝ (n : ℕ) g) (x η z : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ g (x + η * t)) z =
      η ^ n • iteratedDeriv n g (x + η * z) := by
  let h : ℝ → F := fun w ↦ g (x + w)
  have hh_cd : ContDiff ℝ (n : ℕ) h := hg.comp (contDiff_const.add contDiff_id)
  have heq : (fun t : ℝ ↦ g (x + η * t)) = fun t : ℝ ↦ h (η * t) := rfl
  have hsmul := congrFun (iteratedDeriv_comp_const_smul hh_cd η) z
  have hcomp := congrFun (iteratedDeriv_comp_const_add n g x) (η * z)
  have hadd' : iteratedDeriv n h (η * z) = iteratedDeriv n g (x + η * z) := by
    simpa [h] using hcomp
  rw [heq, hsmul, hadd']

private lemma iteratedDeriv_ofReal_pow (j k : ℕ) (z : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ j) z =
      (j.descFactorial k : ℂ) * (z : ℂ) ^ (j - k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun t : ℝ ↦ (j.descFactorial k : ℂ) * (t : ℂ) ^ (j - k))
        ((j.descFactorial k : ℂ) * ((j - k : ℕ) * (z : ℂ) ^ (j - k - 1))) z := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
      simpa [mul_one] using ((h1.fun_pow (j - k)).const_mul (j.descFactorial k : ℂ))
    rw [hd.deriv, show j - (k + 1) = j - k - 1 by omega, Nat.descFactorial_succ]
    push_cast
    ring

private lemma iteratedDeriv_comp_affine_mul_pow (g : ℝ → ℂ) (x η : ℝ) (j l : ℕ)
    (hg : ContDiff ℝ (l : ℕ) g) (z : ℝ) :
    iteratedDeriv l (fun t : ℝ ↦ g (x + η * t) * (t : ℂ) ^ j) z =
      ∑ i ∈ Finset.range (l + 1),
        (l.choose i : ℂ) * ((η : ℂ) ^ i * iteratedDeriv i g (x + η * z)) *
          ((j.descFactorial (l - i) : ℂ) * (z : ℂ) ^ (j - (l - i))) := by
  have hg1 : ContDiffAt ℝ (l : ℕ) (fun t : ℝ ↦ g (x + η * t)) z :=
    (hg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
  have hg2 : ContDiffAt ℝ (l : ℕ) (fun t : ℝ ↦ (t : ℂ) ^ j) z :=
    (Complex.ofRealCLM.contDiff.pow j).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul hg1 hg2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hg_i : ContDiff ℝ (i : ℕ) g := hg.of_le (by exact_mod_cast hil)
  rw [iteratedDeriv_comp_affine hg_i x η z, iteratedDeriv_ofReal_pow j (l - i) z,
    Complex.real_smul, Complex.ofReal_pow]

private lemma abs_pow_le_one_add_pow {m M : ℕ} (hm : m ≤ M) (z : ℝ) :
    |z| ^ m ≤ 1 + |z| ^ M := by
  by_cases hz : |z| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg z) hz).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ (not_le.mp hz).le hm).trans (le_add_of_nonneg_left zero_le_one)

private lemma descFactorial_le_pow (j k : ℕ) : j.descFactorial k ≤ j ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le j k) ih

private lemma norm_iteratedDeriv_prod_le {f h : ℝ → ℂ} {l : ℕ} {B₁ B₂ W z : ℝ}
    (hf : ContDiff ℝ (l : ℕ) f) (hh : ContDiff ℝ (l : ℕ) h)
    (hB₁ : 0 ≤ B₁)
    (hf_bd : ∀ i ≤ l, ‖iteratedDeriv i f z‖ ≤ B₁)
    (hh_bd : ∀ i ≤ l, ‖iteratedDeriv i h z‖ ≤ B₂ * W) :
    ‖iteratedDeriv l (fun t ↦ f t * h t) z‖ ≤ (2 : ℝ) ^ l * B₁ * B₂ * W := by
  rw [iteratedDeriv_fun_mul (hf.contDiffAt) (hh.contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∑ i ∈ Finset.range (l + 1),
      ‖(l.choose i : ℂ) * iteratedDeriv i f z * iteratedDeriv (l - i) h z‖ ≤
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (B₁ * (B₂ * W)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (hf_bd i hil) (hh_bd (l - i) (Nat.sub_le l i))
      (norm_nonneg _) hB₁
  refine hsum.trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  ring

end ShiftIdentities

/-! ### 2. Amplitude and Exponential Phase Derivative Estimates (`aux_k`) -/

section AuxKSection

private def gammaPhi (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q j : ℕ) (u : ℝ) : ℂ :=
  if j ≤ q then deriv (pTilde ϕ m (j + 1)) u + ((j + 2 : ℕ) : ℂ) * pTilde ϕ m (j + 2) u
  else deriv (pTilde ϕ m (j + 1)) u

private lemma contDiff_aTilde_shift {Ak : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {n p qa : ℕ}
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak)
    (hAk_bd : ∀ i ≤ n, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ak z‖ ≤ B)
    (hm_cd : ContDiff ℝ (p + 1 : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ p + 1 → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm)
    (hqan : qa + p ≤ n) {X : ℝ → ℝ} (hm_inv : ∀ u : ℝ, X (m u) = u) (x η : ℝ) :
    ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ ATildeTerm Ak X qa x (m (x + η * z))) := by
  have heq : (fun z : ℝ ↦ ATildeTerm Ak X qa x (m (x + η * z))) =
      fun z : ℝ ↦ ∑ j ∈ Finset.range (qa + 1),
        aTilde Ak m j (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ j := by
    ext z
    simpa only [Complex.ofReal_mul] using ATildeTerm_m_shift_eq Ak hm_inv qa x (η * z)
  rw [heq]
  refine ContDiff.sum fun j hj ↦ ?_
  have hjqa : j ≤ qa := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have ha := (bounded_iteratedDeriv_aTilde hAk_cd hAk_bd hm_cd hm_bd j p
    (by omega) (Nat.le_succ p)).1
  have h1 : ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ aTilde Ak m j (x + η * z)) :=
    ha.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have h2 : ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ ((η : ℂ) * (z : ℂ)) ^ j) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow j).of_le le_top
  exact h1.mul h2

private lemma contDiff_ATilde_shift {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {c₀X c₁X : ℝ} (hA1 : AssumpA1 A ϕ X p q) (hA3 : AssumpA3 X c₀X c₁X) (ω x η : ℝ) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ ATilde A X q ω x (m (x + η * z))) := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hA1.2.2.2.1 hA1.2.2.2.2
  have heq : (fun z : ℝ ↦ ATilde A X q ω x (m (x + η * z))) =
      fun z : ℝ ↦ ∑ k ∈ Finset.range (q / 2 + 1),
        ATildeTerm (A k) X (q - 2 * k) x (m (x + η * z)) *
          (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) := by
    ext z; rw [ATilde_def]
  rw [heq]
  refine ContDiff.sum fun k hk ↦ ?_
  have hkq : k ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2k : 2 * k ≤ q := by omega
  have hAk := hA1.2.1 k hkq
  exact (contDiff_aTilde_shift hAk.1 hAk.2 hm_cd hm_bd (by omega) hm_inv x η).mul contDiff_const

private lemma contDiff_phiTilde_shift {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 : ℝ}
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ) (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hm_inv : ∀ u : ℝ, X (m u) = u) (hm_cd : ContDiff ℝ (p + 1 : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ p + 1 → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm)
    (x η : ℝ) :
    ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ phiTilde ϕ X q x (m (x + η * z))) := by
  have heq : (fun z : ℝ ↦ phiTilde ϕ X q x (m (x + η * z))) =
      fun z : ℝ ↦ ∑ j ∈ Finset.range (q + 3),
        pTilde ϕ m j (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ j := by
    ext z; simpa only [Complex.ofReal_mul] using phiTilde_m_shift_eq ϕ hm_inv q x (η * z)
  rw [heq]
  refine ContDiff.sum fun j hj ↦ ?_
  have hjq : j ≤ q + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hp_cd := (bounded_iteratedDeriv_pTilde hϕ_cd hA2 hm_inv hm_cd hm_bd j p
    (by omega) (Nat.le_succ p)).1
  have h1 : ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ pTilde ϕ m j (x + η * z)) :=
    hp_cd.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have h2 : ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ ((η : ℂ) * (z : ℂ)) ^ j) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow j).of_le le_top
  exact h1.mul h2

private lemma deriv_phiTilde_m_shift_eq {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 : ℝ}
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ) (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hCR : IsCentralRayPhase ϕ X)
    (hm_inv : ∀ u : ℝ, X (m u) = u) (hm_cd : ContDiff ℝ (p + 1 : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ p + 1 → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm)
    (x η z : ℝ) :
    deriv (fun z' : ℝ ↦ phiTilde ϕ X q x (m (x + η * z'))) z =
      (η : ℂ) ^ 2 * ∑ j ∈ Finset.range (q + 2),
        gammaPhi ϕ m q j (x + η * z) * (η : ℂ) ^ j * (z : ℂ) ^ (j + 1) := by
  have heq : (fun z' : ℝ ↦ phiTilde ϕ X q x (m (x + η * z'))) =
      fun z' : ℝ ↦ ∑ j ∈ Finset.range (q + 3),
        pTilde ϕ m j (x + η * z') * ((η : ℂ) * (z' : ℂ)) ^ j := by
    ext z'; simpa only [Complex.ofReal_mul] using phiTilde_m_shift_eq ϕ hm_inv q x (η * z')
  rw [heq]
  have hp_cd1 : ∀ j ≤ q + 2, ContDiff ℝ (1 : ℕ) (pTilde ϕ m j) := fun j hj ↦
    (bounded_iteratedDeriv_pTilde hϕ_cd hA2 hm_inv hm_cd hm_bd j 1
      (by omega) (Nat.le_add_left 1 p)).1
  have hd_aff : HasDerivAt (fun t : ℝ ↦ x + η * t) η z := by
    have h1 := (hasDerivAt_const z x).fun_add ((hasDerivAt_id z).const_mul η)
    simpa [mul_one] using h1
  have hd_p : ∀ j ≤ q + 2, HasDerivAt (fun t : ℝ ↦ pTilde ϕ m j (x + η * t))
      ((η : ℂ) * deriv (pTilde ϕ m j) (x + η * z)) z := fun j hj ↦ by
    have hdiff := (((hp_cd1 j hj).differentiable one_ne_zero) (x + η * z)).hasDerivAt
    simpa [Function.comp_def, Complex.real_smul] using hdiff.scomp z hd_aff
  have hd_pow : ∀ j : ℕ, HasDerivAt (fun t : ℝ ↦ ((η : ℂ) * (t : ℂ)) ^ j)
      ((j : ℂ) * (η : ℂ) ^ j * (z : ℂ) ^ (j - 1)) z := fun j ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (η : ℂ) * (t : ℂ)) (η : ℂ) z := by
      simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (η : ℂ)
    have hp := hlin.fun_pow j
    cases j with
    | zero => simpa using hp
    | succ j' =>
      refine hp.congr_deriv ?_
      simp only [Nat.add_sub_cancel, mul_pow]
      ring
  have hd_term : ∀ j ∈ Finset.range (q + 3),
      HasDerivAt (fun t : ℝ ↦ pTilde ϕ m j (x + η * t) * ((η : ℂ) * (t : ℂ)) ^ j)
        ((η : ℂ) * deriv (pTilde ϕ m j) (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ j +
          pTilde ϕ m j (x + η * z) * ((j : ℂ) * (η : ℂ) ^ j * (z : ℂ) ^ (j - 1))) z :=
    fun j hj ↦ (hd_p j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).fun_mul (hd_pow j)
  rw [(HasDerivAt.fun_sum hd_term).deriv, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  have hsplit : ∑ j ∈ Finset.range (q + 2),
      ((η : ℂ) * deriv (pTilde ϕ m (j + 1)) (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ (j + 1) +
        pTilde ϕ m (j + 1) (x + η * z) *
          (((j + 1 : ℕ) : ℂ) * (η : ℂ) ^ (j + 1) * (z : ℂ) ^ j)) =
      (∑ j ∈ Finset.range (q + 2),
        (η : ℂ) * deriv (pTilde ϕ m (j + 1)) (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ (j + 1)) +
      (∑ j ∈ Finset.range (q + 2),
        pTilde ϕ m (j + 1) (x + η * z) *
          (((j + 1 : ℕ) : ℂ) * (η : ℂ) ^ (j + 1) * (z : ℂ) ^ j)) :=
    Finset.sum_add_distrib
  rw [hsplit, Finset.sum_range_succ' (f := fun j ↦ pTilde ϕ m (j + 1) (x + η * z) *
    (((j + 1 : ℕ) : ℂ) * (η : ℂ) ^ (j + 1) * (z : ℂ) ^ j)) (q + 1)]
  simp only [zero_add, Nat.cast_one, pow_one, pow_zero, mul_one]
  have hzero : (η : ℂ) * deriv (pTilde ϕ m 0) (x + η * z) +
      pTilde ϕ m 1 (x + η * z) * (1 * (η : ℂ)) = 0 := by
    have h01 := pTilde_zero_deriv_add_pTilde_one_eq_zero (hϕ_cd.of_le (by exact_mod_cast
      (by omega : 1 ≤ p + q + 4))) (hm_cd.of_le (by exact_mod_cast (by omega : 1 ≤ p + 1)))
      hm_inv hCR (x + η * z)
    calc (η : ℂ) * deriv (pTilde ϕ m 0) (x + η * z) +
          pTilde ϕ m 1 (x + η * z) * (1 * (η : ℂ))
        = (η : ℂ) * (deriv (pTilde ϕ m 0) (x + η * z) + pTilde ϕ m 1 (x + η * z)) := by ring
      _ = (η : ℂ) * 0 := by rw [h01]
      _ = 0 := mul_zero _
  have hreorg :
      (∑ j ∈ Finset.range (q + 2),
        (η : ℂ) * deriv (pTilde ϕ m (j + 1)) (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ (j + 1)) +
      ((∑ k ∈ Finset.range (q + 1),
        pTilde ϕ m (k + 1 + 1) (x + η * z) *
          (((k + 1 + 1 : ℕ) : ℂ) * (η : ℂ) ^ (k + 1 + 1) * (z : ℂ) ^ (k + 1))) +
        pTilde ϕ m 1 (x + η * z) * (1 * (η : ℂ))) +
      (η : ℂ) * deriv (pTilde ϕ m 0) (x + η * z) =
      (∑ j ∈ Finset.range (q + 2),
        (η : ℂ) * deriv (pTilde ϕ m (j + 1)) (x + η * z) * ((η : ℂ) * (z : ℂ)) ^ (j + 1)) +
      (∑ j ∈ Finset.range (q + 2),
        (if j ≤ q then
          ((j + 2 : ℕ) : ℂ) * pTilde ϕ m (j + 2) (x + η * z) *
            (η : ℂ) ^ (j + 2) * (z : ℂ) ^ (j + 1)
        else 0)) := by
    rw [Finset.sum_range_succ (f := fun j ↦ if j ≤ q then
      ((j + 2 : ℕ) : ℂ) * pTilde ϕ m (j + 2) (x + η * z) *
        (η : ℂ) ^ (j + 2) * (z : ℂ) ^ (j + 1) else 0) (q + 1)]
    simp only [show ¬ (q + 1 ≤ q) by omega, ↓reduceIte, add_zero]
    have hsum_ite : ∑ j ∈ Finset.range (q + 1),
        (if j ≤ q then ((j + 2 : ℕ) : ℂ) * pTilde ϕ m (j + 2) (x + η * z) *
          (η : ℂ) ^ (j + 2) * (z : ℂ) ^ (j + 1) else 0) =
        ∑ k ∈ Finset.range (q + 1),
          pTilde ϕ m (k + 1 + 1) (x + η * z) *
            (((k + 1 + 1 : ℕ) : ℂ) * (η : ℂ) ^ (k + 1 + 1) * (z : ℂ) ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjq, ↓reduceIte]
      ring
    rw [hsum_ite]
    linear_combination hzero
  rw [hreorg, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gammaPhi]
  split_ifs <;> · rw [mul_pow]; ring

private lemma aux_k_amplitude {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q) (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hc2 : 0 < c₂) (α₀ : ℝ) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ C > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ l ≤ p, ∀ ω x z : ℝ,
      c₂ ≤ ω → |z| ≤ α / beamWidth ϕ m ω x →
        ‖iteratedDeriv l (fun z' ↦ ATilde A X q ω x (m (x + beamWidth ϕ m ω x * z'))) z‖ ≤ C := by
  intro m
  have hp : 2 ≤ p := hA1.1
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hA1.2.2.2.1 hA1.2.2.2.2
  have ha_bd : ∀ k : Fin (q / 2 + 1), ∀ j : Fin (q - 2 * k.1 + 1), ∀ i : Fin (p + 1),
      ∃ B : ℝ, ∀ u : ℝ, ‖iteratedDeriv i.1 (aTilde (A k.1) m j.1) u‖ ≤ B := by
    intro k j i
    have hkq : k.1 ≤ q / 2 := Nat.lt_succ_iff.mp k.2
    have h2k : 2 * k.1 ≤ q := by omega
    have hjq : j.1 ≤ q - 2 * k.1 := Nat.lt_succ_iff.mp j.2
    have hip : i.1 ≤ p := Nat.lt_succ_iff.mp i.2
    have hAk := hA1.2.1 k.1 hkq
    exact (bounded_iteratedDeriv_aTilde hAk.1 hAk.2 hm_cd hm_bd j.1 i.1
      (by omega) (hip.trans (Nat.le_succ p))).2
  choose Ba hBa using ha_bd
  let B_max : ℝ := ∑ k : Fin (q / 2 + 1), ∑ j : Fin (q - 2 * k.1 + 1),
    ∑ i : Fin (p + 1), max (Ba k j i) 0
  have hB_nonneg : 0 ≤ B_max := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hBa_le : ∀ (k : Fin (q / 2 + 1)) (j : Fin (q - 2 * k.1 + 1)) (i : Fin (p + 1)) (u : ℝ),
      ‖iteratedDeriv i.1 (aTilde (A k.1) m j.1) u‖ ≤ B_max := fun k j i u ↦ by
    refine (hBa k j i u).trans ((le_max_left (Ba k j i) 0).trans ?_)
    have h1 : max (Ba k j i) 0 ≤ ∑ i' : Fin (p + 1), max (Ba k j i') 0 :=
      Finset.single_le_sum (fun i' _ ↦ le_max_right (Ba k j i') 0) (Finset.mem_univ i)
    have h2 : (∑ i' : Fin (p + 1), max (Ba k j i') 0) ≤
        ∑ j' : Fin (q - 2 * k.1 + 1), ∑ i' : Fin (p + 1), max (Ba k j' i') 0 :=
      Finset.single_le_sum (f := fun j' ↦ ∑ i' : Fin (p + 1), max (Ba k j' i') 0)
        (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
    have h3 : (∑ j' : Fin (q - 2 * k.1 + 1), ∑ i' : Fin (p + 1), max (Ba k j' i') 0) ≤ B_max :=
      Finset.single_le_sum
        (f := fun k' ↦ ∑ j' : Fin (q - 2 * k'.1 + 1), ∑ i' : Fin (p + 1), max (Ba k' j' i') 0)
        (fun k' _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ k)
    exact h1.trans (h2.trans h3)
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let M_η : ℝ := max 1 η_max
  let M_α : ℝ := max 1 α₀
  let M_q : ℝ := (max 1 q : ℕ)
  let C_k : ℝ := ∑ k : Fin (q / 2 + 1), c₂⁻¹ ^ k.1
  let C_term : ℝ := (2 : ℝ) ^ p * B_max * M_q ^ p * M_α ^ q * M_η ^ p
  let C : ℝ := C_k * ((q + 1 : ℕ) : ℝ) * C_term + 1
  refine ⟨C, by positivity, fun α hα hα_le l hl ω x z hω hz ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  have hηz : η * |z| ≤ α₀ :=
    ((mul_le_mul_of_nonneg_left hz hη_pos.le).trans_eq (mul_div_cancel₀ α hη_pos.ne')).trans hα_le
  have hAT_eq : (fun z' : ℝ ↦ ATilde A X q ω x (m (x + η * z'))) =
      fun z' : ℝ ↦ ∑ k ∈ Finset.range (q / 2 + 1),
        (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) *
          ATildeTerm (A k) X (q - 2 * k) x (m (x + η * z')) := by
    ext z'; rw [ATilde_def]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hAT_eq, iteratedDeriv_fun_sum (fun k hk ↦ ?_)]
  · refine (norm_sum_le _ _).trans ?_
    have hsum_k : ∑ k ∈ Finset.range (q / 2 + 1),
        ‖iteratedDeriv l (fun z' ↦ (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) *
          ATildeTerm (A k) X (q - 2 * k) x (m (x + η * z'))) z‖ ≤
        ∑ k : Fin (q / 2 + 1), c₂⁻¹ ^ k.1 * ((q + 1 : ℕ) : ℝ) * C_term := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, norm_mul]
      have hω_k : ‖(Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ))‖ ≤ c₂⁻¹ ^ k.1 := by
        rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos, ← inv_pow]
        exact pow_le_pow_left₀ (inv_pos.mpr hω_pos).le (inv_anti₀ hc2 hω) k.1
      have hkq : k.1 ≤ q / 2 := Nat.lt_succ_iff.mp k.2
      have h2k : 2 * k.1 ≤ q := by omega
      have hAk := hA1.2.1 k.1 hkq
      have hterm_eq : (fun z' : ℝ ↦ ATildeTerm (A k.1) X (q - 2 * k.1) x (m (x + η * z'))) =
          fun z' : ℝ ↦ ∑ j ∈ Finset.range (q - 2 * k.1 + 1),
            (η : ℂ) ^ j * (aTilde (A k.1) m j (x + η * z') * (z' : ℂ) ^ j) := by
        ext z'; rw [ATildeTerm_m_shift_eq (A k.1) hm_inv (q - 2 * k.1) x (η * z')]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Complex.ofReal_mul, mul_pow]; ring
      have hAT_bound : ‖iteratedDeriv l (fun z' ↦
          ATildeTerm (A k.1) X (q - 2 * k.1) x (m (x + η * z'))) z‖ ≤
          ((q + 1 : ℕ) : ℝ) * C_term := by
        rw [hterm_eq, iteratedDeriv_fun_sum (fun j hj ↦ ?_)]
        · refine (norm_sum_le _ _).trans ?_
          have hsum_j : ∑ j ∈ Finset.range (q - 2 * k.1 + 1),
              ‖iteratedDeriv l (fun z' ↦
                (η : ℂ) ^ j * (aTilde (A k.1) m j (x + η * z') * (z' : ℂ) ^ j)) z‖ ≤
              ∑ _j ∈ Finset.range (q - 2 * k.1 + 1), C_term := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjqa : j ≤ q - 2 * k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have ha_cd := (bounded_iteratedDeriv_aTilde hAk.1 hAk.2 hm_cd hm_bd j l
              (by omega) (hl.trans (Nat.le_succ p))).1
            rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine_mul_pow _ x η j l ha_cd z,
              Finset.mul_sum]
            refine (norm_sum_le _ _).trans ?_
            have hsum_i : ∑ i ∈ Finset.range (l + 1),
                ‖(η : ℂ) ^ j * ((l.choose i : ℂ) * ((η : ℂ) ^ i *
                  iteratedDeriv i (aTilde (A k.1) m j) (x + η * z)) *
                  ((j.descFactorial (l - i) : ℂ) * (z : ℂ) ^ (j - (l - i))))‖ ≤
                ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
                  (B_max * M_q ^ p * M_α ^ q * M_η ^ p) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              by_cases hli : l - i ≤ j
              · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
                  Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos hη_pos, Complex.norm_real, Real.norm_eq_abs]
                have hηj_pow : η ^ j * |z| ^ (j - (l - i)) =
                    (η * |z|) ^ (j - (l - i)) * η ^ (l - i) := by
                  calc η ^ j * |z| ^ (j - (l - i))
                      = η ^ ((j - (l - i)) + (l - i)) * |z| ^ (j - (l - i)) := by
                          rw [Nat.sub_add_cancel hli]
                    _ = (η ^ (j - (l - i)) * η ^ (l - i)) * |z| ^ (j - (l - i)) := by
                          rw [pow_add]
                    _ = (η * |z|) ^ (j - (l - i)) * η ^ (l - i) := by rw [mul_pow]; ring
                have hba : ‖iteratedDeriv i (aTilde (A k.1) m j) (x + η * z)‖ ≤ B_max :=
                  hBa_le k ⟨j, Nat.lt_succ_of_le hjqa⟩ ⟨i, Nat.lt_succ_of_le (hil.trans hl)⟩ _
                have hdesc : (j.descFactorial (l - i) : ℝ) ≤ M_q ^ p := by
                  have h1 : j.descFactorial (l - i) ≤ j ^ (l - i) :=
                    descFactorial_le_pow j (l - i)
                  have h2 : j ^ (l - i) ≤ (max 1 q) ^ (l - i) :=
                    Nat.pow_le_pow_left (by omega : j ≤ max 1 q) _
                  have h3 : (max 1 q) ^ (l - i) ≤ (max 1 q) ^ p :=
                    Nat.pow_le_pow_right (by omega : 0 < max 1 q) (by omega : l - i ≤ p)
                  dsimp only [M_q]
                  exact_mod_cast h1.trans (h2.trans h3)
                have hα_pow : (η * |z|) ^ (j - (l - i)) ≤ M_α ^ q := by
                  calc (η * |z|) ^ (j - (l - i))
                      ≤ M_α ^ (j - (l - i)) := pow_le_pow_left₀ (by positivity)
                          (hηz.trans (le_max_right _ _)) _
                    _ ≤ M_α ^ q := pow_le_pow_right₀ (le_max_left _ _) (by omega)
                have hη_prod : η ^ i * η ^ (l - i) ≤ M_η ^ p := by
                  rw [← pow_add, show i + (l - i) = l by omega]
                  calc η ^ l ≤ M_η ^ l := pow_le_pow_left₀ hη_pos.le
                          (hη_le.trans (le_max_right _ _)) l
                    _ ≤ M_η ^ p := pow_le_pow_right₀ (le_max_left _ _) hl
                calc η ^ j * ((l.choose i : ℝ) *
                        (η ^ i * ‖iteratedDeriv i (aTilde (A k.1) m j) (x + η * z)‖) *
                        ((j.descFactorial (l - i) : ℝ) * |z| ^ (j - (l - i))))
                    = (l.choose i : ℝ) * (‖iteratedDeriv i (aTilde (A k.1) m j) (x + η * z)‖ *
                        (j.descFactorial (l - i) : ℝ) * (η ^ j * |z| ^ (j - (l - i))) *
                        η ^ i) := by ring
                  _ = (l.choose i : ℝ) * (‖iteratedDeriv i (aTilde (A k.1) m j) (x + η * z)‖ *
                        (j.descFactorial (l - i) : ℝ) * (η * |z|) ^ (j - (l - i)) *
                        (η ^ i * η ^ (l - i))) := by rw [hηj_pow]; ring
                  _ ≤ (l.choose i : ℝ) * (B_max * M_q ^ p * M_α ^ q * M_η ^ p) := by gcongr
              · have h0 : j.descFactorial (l - i) = 0 :=
                  Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hli)
                simp only [h0, Nat.cast_zero, zero_mul, mul_zero, norm_zero]
                positivity
            refine hsum_i.trans ?_
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
              Nat.cast_ofNat]
            have h2lp : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hl
            calc (2 : ℝ) ^ l * (B_max * M_q ^ p * M_α ^ q * M_η ^ p)
                ≤ (2 : ℝ) ^ p * (B_max * M_q ^ p * M_α ^ q * M_η ^ p) := by gcongr
              _ = C_term := by dsimp only [C_term]; ring
          refine hsum_j.trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcard : ((q - 2 * k.1 + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : q - 2 * k.1 + 1 ≤ q + 1)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
        · have hjqa : j ≤ q - 2 * k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have ha_cd := (bounded_iteratedDeriv_aTilde hAk.1 hAk.2 hm_cd hm_bd j l
            (by omega) (hl.trans (Nat.le_succ p))).1
          exact (contDiff_const.mul ((ha_cd.comp (contDiff_const.add
            (contDiff_const.mul contDiff_id))).mul
              ((Complex.ofRealCLM.contDiff.pow j).of_le le_top))).contDiffAt
      exact (mul_le_mul hω_k hAT_bound (norm_nonneg _) (by positivity)).trans_eq (by ring)
    refine hsum_k.trans ?_
    have heq_sum : ∑ k : Fin (q / 2 + 1), c₂⁻¹ ^ k.1 * ((q + 1 : ℕ) : ℝ) * C_term =
        C_k * ((q + 1 : ℕ) : ℝ) * C_term := by
      simp_rw [← Finset.sum_mul, C_k]
    rw [heq_sum]
    linarith
  · have hkq : k ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k : 2 * k ≤ q := by omega
    have hAk := hA1.2.1 k hkq
    exact (contDiff_const.mul ((contDiff_aTilde_shift hAk.1 hAk.2 hm_cd hm_bd
      (by omega) hm_inv x η).of_le (by exact_mod_cast hl))).contDiffAt

private lemma aux_k_cexp {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q) (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ α₀ > 0, ∃ C' > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ l ≤ p, ∀ ω x z : ℝ,
      c₂ ≤ ω → |z| ≤ α / beamWidth ϕ m ω x →
        ‖iteratedDeriv l (fun z' ↦
          Complex.exp (Complex.I * (ω : ℂ) *
            phiTilde ϕ X q x (m (x + beamWidth ϕ m ω x * z')))) z‖ ≤
          C' * Real.exp (-z ^ 2 / 5) := by
  intro m
  have hp : 2 ≤ p := hA1.1
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hA1.2.2.2.1 hA1.2.2.2.2
  obtain ⟨α₀, hα₀_pos, C₀, hC₀_pos, hphi0⟩ := norm_cexp_phiTilde_le_exp_neg_quarter hA1.1
    hA1.2.2.1 hA1.2.2.2.1 hA1.2.2.2.2 hA2 hA3 hA4 hCR hc2
  have hp_bd : ∀ j : Fin (q + 2), ∀ r : Fin p,
      ∃ B : ℝ, ∀ u : ℝ, ‖iteratedDeriv r.1 (gammaPhi ϕ m q j.1) u‖ ≤ B := by
    intro j r
    have hjq : j.1 ≤ q + 1 := Nat.lt_succ_iff.mp j.2
    have hrp : r.1 ≤ p - 1 := by omega
    have h1 := (bounded_iteratedDeriv_pTilde hA1.2.2.1 hA2 hm_inv hm_cd hm_bd (j.1 + 1)
      (r.1 + 1) (by omega) (by omega)).2
    obtain ⟨B1, hB1⟩ := h1
    by_cases hjq0 : j.1 ≤ q
    · obtain ⟨B2, hB2⟩ := (bounded_iteratedDeriv_pTilde hA1.2.2.1 hA2 hm_inv hm_cd hm_bd
        (j.1 + 2) r.1 (by omega) (by omega)).2
      refine ⟨max B1 0 + ((j.1 + 2 : ℕ) : ℝ) * max B2 0, fun u ↦ ?_⟩
      have hcd1 : ContDiff ℝ (r.1 : ℕ) (deriv (pTilde ϕ m (j.1 + 1))) :=
        contDiff_deriv_of_succ ((bounded_iteratedDeriv_pTilde hA1.2.2.1 hA2 hm_inv hm_cd hm_bd
          (j.1 + 1) (r.1 + 1) (by omega) (by omega)).1)
      have hcd2 : ContDiff ℝ (r.1 : ℕ) (pTilde ϕ m (j.1 + 2)) :=
        (bounded_iteratedDeriv_pTilde hA1.2.2.1 hA2 hm_inv hm_cd hm_bd
          (j.1 + 2) r.1 (by omega) (by omega)).1
      have hgam_eq : gammaPhi ϕ m q j.1 = fun u ↦
          deriv (pTilde ϕ m (j.1 + 1)) u + ((j.1 + 2 : ℕ) : ℂ) * pTilde ϕ m (j.1 + 2) u := by
        ext u; simp [gammaPhi, hjq0]
      rw [hgam_eq, iteratedDeriv_fun_add hcd1.contDiffAt (contDiff_const.mul hcd2).contDiffAt,
        iteratedDeriv_const_mul_field]
      refine (norm_add_le _ _).trans ?_
      rw [← iteratedDeriv_succ', norm_mul, Complex.norm_natCast]
      exact add_le_add ((hB1 u).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_left ((hB2 u).trans (le_max_left _ _)) (Nat.cast_nonneg _))
    · refine ⟨max B1 0, fun u ↦ ?_⟩
      have hgam_eq : gammaPhi ϕ m q j.1 = deriv (pTilde ϕ m (j.1 + 1)) := by
        ext u; simp [gammaPhi, hjq0]
      rw [hgam_eq, ← iteratedDeriv_succ']
      exact (hB1 u).trans (le_max_left _ _)
  choose Bg hBg using hp_bd
  let Bg_max : ℝ := ∑ j : Fin (q + 2), ∑ r : Fin p, max (Bg j r) 0
  have hBg_nonneg : 0 ≤ Bg_max := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hBg_le : ∀ (j : Fin (q + 2)) (r : Fin p) (u : ℝ),
      ‖iteratedDeriv r.1 (gammaPhi ϕ m q j.1) u‖ ≤ Bg_max := fun j r u ↦ by
    refine (hBg j r u).trans ((le_max_left (Bg j r) 0).trans ?_)
    refine (Finset.single_le_sum (fun r' _ ↦ le_max_right (Bg j r') 0)
      (Finset.mem_univ r)).trans ?_
    exact Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      (Finset.mem_univ j)
  have hgam_cd : ∀ j : Fin (q + 2), ContDiff ℝ (p - 1 : ℕ) (gammaPhi ϕ m q j.1) := fun j ↦ by
    have hjq : j.1 ≤ q + 1 := Nat.lt_succ_iff.mp j.2
    have hcd1 : ContDiff ℝ (p - 1 : ℕ) (deriv (pTilde ϕ m (j.1 + 1))) :=
      contDiff_deriv_of_succ ((bounded_iteratedDeriv_pTilde hA1.2.2.1 hA2 hm_inv hm_cd hm_bd
        (j.1 + 1) p (by omega) (Nat.le_succ p)).1.of_le
          (by exact_mod_cast (by omega : p - 1 + 1 ≤ p)))
    by_cases hjq0 : j.1 ≤ q
    · have hcd2 : ContDiff ℝ (p - 1 : ℕ) (pTilde ϕ m (j.1 + 2)) :=
        (bounded_iteratedDeriv_pTilde hA1.2.2.1 hA2 hm_inv hm_cd hm_bd
          (j.1 + 2) (p - 1) (by omega) (by omega)).1
      have hgam_eq : gammaPhi ϕ m q j.1 = fun u ↦
          deriv (pTilde ϕ m (j.1 + 1)) u + ((j.1 + 2 : ℕ) : ℂ) * pTilde ϕ m (j.1 + 2) u := by
        ext u; simp [gammaPhi, hjq0]
      rw [hgam_eq]
      exact hcd1.add (contDiff_const.mul hcd2)
    · have hgam_eq : gammaPhi ϕ m q j.1 = deriv (pTilde ϕ m (j.1 + 1)) := by
        ext u; simp [gammaPhi, hjq0]
      rw [hgam_eq]
      exact hcd1
  let ι := {ω : ℝ // c₂ ≤ ω} × ℝ
  let g : ι → ℝ → ℂ := fun δ z ↦
    Complex.I * (δ.1.1 : ℂ) * phiTilde ϕ X q δ.2 (m (δ.2 + beamWidth ϕ m δ.1.1 δ.2 * z))
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let M_η : ℝ := max 1 η_max
  let C_g : ℝ := c₀φ⁻¹ * ((q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (p - 1) * Bg_max *
    ((q + 2) ^ (p - 1) : ℝ) * M_η ^ (p + q + 1)
  have hg_cd : ∀ δ : ι, ContDiff ℝ (p : ℕ) (g δ) := fun δ ↦
    contDiff_const.mul (contDiff_phiTilde_shift hA1.2.2.1 hA2 hm_inv hm_cd hm_bd
      δ.2 (beamWidth ϕ m δ.1.1 δ.2))
  have hg_bd : ∀ (δ : ι) (k : ℕ) (z : ℝ), 1 ≤ k → k ≤ p →
      ‖iteratedDeriv k (g δ) z‖ ≤ C_g * (1 + |z| ^ ((q + 2 : ℕ) : ℝ)) := by
    intro δ k z hk1 hkp
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hrp : r ≤ p - 1 := by omega
    have hω_pos : 0 < δ.1.1 := hc2.trans_le δ.1.2
    have him_bounds := hA4.imPhiXX_bounds hm_inv δ.2
    have him_pos : 0 < imPhiXX ϕ m δ.2 := hA4.1.trans_le him_bounds.1
    let η : ℝ := beamWidth ϕ m δ.1.1 δ.2
    have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
    have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 δ.1.2 him_bounds.1
    have hmul_c : Complex.I * (δ.1.1 : ℂ) * (η : ℂ) ^ 2 =
        Complex.I / (imPhiXX ϕ m δ.2 : ℂ) := by
      have h1 : (δ.1.1 : ℂ) * (η : ℂ) ^ 2 * (imPhiXX ϕ m δ.2 : ℂ) = 1 := by
        exact_mod_cast mul_beamWidth_sq_mul_imPhiXX hω_pos him_pos
      have him_ne : (imPhiXX ϕ m δ.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him_pos.ne'
      calc Complex.I * (δ.1.1 : ℂ) * (η : ℂ) ^ 2
          = Complex.I * ((δ.1.1 : ℂ) * (η : ℂ) ^ 2 * (imPhiXX ϕ m δ.2 : ℂ)) /
              (imPhiXX ϕ m δ.2 : ℂ) := by field_simp [him_ne]
        _ = Complex.I / (imPhiXX ϕ m δ.2 : ℂ) := by rw [h1, mul_one]
    have hderiv_g : deriv (g δ) = fun z' : ℝ ↦
        (Complex.I / (imPhiXX ϕ m δ.2 : ℂ)) * ∑ j ∈ Finset.range (q + 2),
          (η : ℂ) ^ j * (gammaPhi ϕ m q j (δ.2 + η * z') * (z' : ℂ) ^ (j + 1)) := by
      ext z'
      have hφ_cd1 : ContDiff ℝ (1 : ℕ) (fun t : ℝ ↦ phiTilde ϕ X q δ.2 (m (δ.2 + η * t))) :=
        (contDiff_phiTilde_shift hA1.2.2.1 hA2 hm_inv hm_cd hm_bd δ.2 η).of_le
          (by exact_mod_cast (by omega : 1 ≤ p))
      have hd_const : deriv (fun t : ℝ ↦ Complex.I * (δ.1.1 : ℂ) *
          phiTilde ϕ X q δ.2 (m (δ.2 + η * t))) z' =
          Complex.I * (δ.1.1 : ℂ) * deriv (fun t : ℝ ↦ phiTilde ϕ X q δ.2 (m (δ.2 + η * t))) z' :=
        deriv_const_mul (Complex.I * (δ.1.1 : ℂ)) ((hφ_cd1.differentiable one_ne_zero) z')
      change deriv (fun t : ℝ ↦ Complex.I * (δ.1.1 : ℂ) *
          phiTilde ϕ X q δ.2 (m (δ.2 + η * t))) z' = _
      rw [hd_const, deriv_phiTilde_m_shift_eq hA1.2.2.1 hA2 hCR hm_inv hm_cd hm_bd δ.2 η z',
        ← mul_assoc, hmul_c]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [iteratedDeriv_succ', hderiv_g, iteratedDeriv_const_mul_field, norm_mul]
    have him_inv_bd : ‖Complex.I / (imPhiXX ϕ m δ.2 : ℂ)‖ ≤ c₀φ⁻¹ := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos him_pos,
        one_div]
      exact inv_anti₀ hA4.1 him_bounds.1
    rw [iteratedDeriv_fun_sum (fun j hj ↦ ?_)]
    · have hsum_j : ∑ j ∈ Finset.range (q + 2),
          ‖iteratedDeriv r (fun z' ↦
            (η : ℂ) ^ j * (gammaPhi ϕ m q j (δ.2 + η * z') * (z' : ℂ) ^ (j + 1))) z‖ ≤
          ∑ _j ∈ Finset.range (q + 2), (2 : ℝ) ^ (p - 1) * Bg_max * ((q + 2) ^ (p - 1) : ℝ) *
            M_η ^ (p + q + 1) * (1 + |z| ^ ((q + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjq : j ≤ q + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hgj_cd : ContDiff ℝ (r : ℕ) (gammaPhi ϕ m q j) :=
          (hgam_cd ⟨j, Nat.lt_succ_of_le hjq⟩).of_le (by exact_mod_cast hrp)
        rw [iteratedDeriv_const_mul_field, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hη_pos,
          iteratedDeriv_comp_affine_mul_pow _ δ.2 η (j + 1) r hgj_cd z]
        have hinner : ‖∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℂ) * ((η : ℂ) ^ i * iteratedDeriv i (gammaPhi ϕ m q j) (δ.2 + η * z)) *
              (((j + 1).descFactorial (r - i) : ℂ) * (z : ℂ) ^ (j + 1 - (r - i)))‖ ≤
            (2 : ℝ) ^ (p - 1) * (Bg_max * ((q + 2) ^ (p - 1) : ℝ) * M_η ^ p *
              (1 + |z| ^ ((q + 2 : ℕ) : ℝ))) := by
          refine (norm_sum_le _ _).trans ?_
          have hsum_i : ∑ i ∈ Finset.range (r + 1),
              ‖(r.choose i : ℂ) * ((η : ℂ) ^ i *
                  iteratedDeriv i (gammaPhi ϕ m q j) (δ.2 + η * z)) *
                (((j + 1).descFactorial (r - i) : ℂ) * (z : ℂ) ^ (j + 1 - (r - i)))‖ ≤
              ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
                (Bg_max * ((q + 2) ^ (p - 1) : ℝ) * M_η ^ p *
                  (1 + |z| ^ ((q + 2 : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
              Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos,
              Complex.norm_real, Real.norm_eq_abs]
            have hbg : ‖iteratedDeriv i (gammaPhi ϕ m q j) (δ.2 + η * z)‖ ≤ Bg_max :=
              hBg_le ⟨j, Nat.lt_succ_of_le hjq⟩ ⟨i, by omega⟩ _
            have hdesc : ((j + 1).descFactorial (r - i) : ℝ) ≤ ((q + 2) ^ (p - 1) : ℝ) := by
              have h1 : (j + 1).descFactorial (r - i) ≤ (j + 1) ^ (r - i) :=
                descFactorial_le_pow (j + 1) (r - i)
              have h2 : (j + 1) ^ (r - i) ≤ (q + 2) ^ (r - i) :=
                Nat.pow_le_pow_left (by omega : j + 1 ≤ q + 2) _
              have h3 : (q + 2) ^ (r - i) ≤ (q + 2) ^ (p - 1) :=
                Nat.pow_le_pow_right (by omega : 0 < q + 2) (by omega : r - i ≤ p - 1)
              exact_mod_cast h1.trans (h2.trans h3)
            have hηi : η ^ i ≤ M_η ^ p := by
              calc η ^ i ≤ M_η ^ i := pow_le_pow_left₀ hη_pos.le
                      (hη_le.trans (le_max_right _ _)) i
                _ ≤ M_η ^ p := pow_le_pow_right₀ (le_max_left _ _) (by omega)
            have hzpow : |z| ^ (j + 1 - (r - i)) ≤ 1 + |z| ^ ((q + 2 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              exact abs_pow_le_one_add_pow (by omega : j + 1 - (r - i) ≤ q + 2) z
            calc (r.choose i : ℝ) * (η ^ i *
                    ‖iteratedDeriv i (gammaPhi ϕ m q j) (δ.2 + η * z)‖) *
                    (((j + 1).descFactorial (r - i) : ℝ) * |z| ^ (j + 1 - (r - i)))
                = (r.choose i : ℝ) * (‖iteratedDeriv i (gammaPhi ϕ m q j) (δ.2 + η * z)‖ *
                    ((j + 1).descFactorial (r - i) : ℝ) * η ^ i *
                    |z| ^ (j + 1 - (r - i))) := by ring
              _ ≤ (r.choose i : ℝ) * (Bg_max * ((q + 2) ^ (p - 1) : ℝ) * M_η ^ p *
                    (1 + |z| ^ ((q + 2 : ℕ) : ℝ))) := by gcongr
          refine hsum_i.trans ?_
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
            Nat.cast_ofNat]
          have h2rp : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (p - 1) := pow_le_pow_right₀ (by norm_num) hrp
          gcongr
        have hηj : η ^ j ≤ M_η ^ (q + 1) := by
          calc η ^ j ≤ M_η ^ j := pow_le_pow_left₀ hη_pos.le
                  (hη_le.trans (le_max_right _ _)) j
            _ ≤ M_η ^ (q + 1) := pow_le_pow_right₀ (le_max_left _ _) hjq
        calc η ^ j * ‖∑ i ∈ Finset.range (r + 1), _‖
            ≤ η ^ j * ((2 : ℝ) ^ (p - 1) * (Bg_max * ((q + 2) ^ (p - 1) : ℝ) * M_η ^ p *
                (1 + |z| ^ ((q + 2 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hinner (pow_nonneg hη_pos.le j)
          _ ≤ M_η ^ (q + 1) * ((2 : ℝ) ^ (p - 1) * (Bg_max * ((q + 2) ^ (p - 1) : ℝ) *
                M_η ^ p * (1 + |z| ^ ((q + 2 : ℕ) : ℝ)))) := by gcongr
          _ = (2 : ℝ) ^ (p - 1) * Bg_max * ((q + 2) ^ (p - 1) : ℝ) * M_η ^ (p + q + 1) *
                (1 + |z| ^ ((q + 2 : ℕ) : ℝ)) := by
              rw [show p + q + 1 = (q + 1) + p by omega, pow_add]; ring
      have htot : ‖∑ j ∈ Finset.range (q + 2), iteratedDeriv r (fun z' ↦ (η : ℂ) ^ j *
            (gammaPhi ϕ m q j (δ.2 + η * z') * (z' : ℂ) ^ (j + 1))) z‖ ≤
          ((q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (p - 1) * Bg_max * ((q + 2) ^ (p - 1) : ℝ) *
            M_η ^ (p + q + 1) * (1 + |z| ^ ((q + 2 : ℕ) : ℝ)) := by
        refine (norm_sum_le _ _).trans (hsum_j.trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      calc ‖Complex.I / (imPhiXX ϕ m δ.2 : ℂ)‖ * ‖∑ j ∈ Finset.range (q + 2), _‖
          ≤ c₀φ⁻¹ * (((q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (p - 1) * Bg_max * ((q + 2) ^ (p - 1) : ℝ) *
              M_η ^ (p + q + 1) * (1 + |z| ^ ((q + 2 : ℕ) : ℝ))) :=
            mul_le_mul him_inv_bd htot (norm_nonneg _) (inv_pos.mpr hA4.1).le
        _ = C_g * (1 + |z| ^ ((q + 2 : ℕ) : ℝ)) := by dsimp only [C_g]; ring
    · have hjq : j ≤ q + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hgj_cd : ContDiff ℝ (r : ℕ) (gammaPhi ϕ m q j) :=
        (hgam_cd ⟨j, Nat.lt_succ_of_le hjq⟩).of_le (by exact_mod_cast hrp)
      exact (contDiff_const.mul ((hgj_cd.comp (contDiff_const.add
        (contDiff_const.mul contDiff_id))).mul
          ((Complex.ofRealCLM.contDiff.pow (j + 1)).of_le le_top))).contDiffAt
  obtain ⟨K, hK⟩ := norm_iteratedDeriv_cexp_le g hg_cd (Nat.cast_nonneg (q + 2)) hg_bd
  let K_max : ℝ := ∑ l ∈ Finset.Icc 1 p, max (K l) 0
  have hK_nonneg : 0 ≤ K_max := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  let absK : ℝ := 1 + (((((q + 2) * p)! : ℕ)) : ℝ) / (1 / 20 : ℝ) ^ ((q + 2) * p)
  let C' : ℝ := max C₀ (K_max * C₀ * 2 * (1 + absK))
  refine ⟨α₀, hα₀_pos, C', lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun α hα hα_le l hl ω x z hω hz ↦ ?_⟩
  cases l with
  | zero =>
    rw [iteratedDeriv_zero]
    have h0 := hphi0 α hα hα_le ω x z hω hz
    have hexp : Real.exp (-z ^ 2 / 4) ≤ Real.exp (-z ^ 2 / 5) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg z])
    exact h0.trans ((mul_le_mul_of_nonneg_left hexp hC₀_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  | succ l' =>
    have h1l : 1 ≤ l' + 1 := Nat.succ_pos l'
    let δ : ι := (⟨ω, hω⟩, x)
    have hk_bd := hK δ (l' + 1) z h1l hl
    have hK_le : K (l' + 1) ≤ K_max := (le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (K j) 0) (Finset.mem_Icc.mpr ⟨h1l, hl⟩))
    have h0 : ‖Complex.exp (g δ z)‖ ≤ C₀ * Real.exp (-z ^ 2 / 4) :=
      hphi0 α hα hα_le ω x z hω hz
    have hrpow_le : 1 + |z| ^ (((q + 2 : ℕ) : ℝ) * ((l' + 1 : ℕ) : ℝ)) ≤
        2 * (1 + |z| ^ ((q + 2) * p)) := by
      have hcast : ((q + 2 : ℕ) : ℝ) * ((l' + 1 : ℕ) : ℝ) = (((q + 2) * (l' + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, Real.rpow_natCast]
      have hpow := abs_pow_le_one_add_pow (Nat.mul_le_mul_left (q + 2) hl) z
      linarith [pow_nonneg (abs_nonneg z) ((q + 2) * p)]
    have habs_le : 1 + |z| ^ ((q + 2) * p) ≤ (1 + absK) * Real.exp ((1 / 20 : ℝ) * z ^ 2) := by
      have h1 : 1 ≤ Real.exp ((1 / 20 : ℝ) * z ^ 2) := Real.one_le_exp (by positivity)
      have h2 := abs_pow_le_mul_exp_sq ((q + 2) * p) (by norm_num : (0 : ℝ) < 1 / 20) z
      calc 1 + |z| ^ ((q + 2) * p)
          ≤ 1 * Real.exp ((1 / 20 : ℝ) * z ^ 2) + absK * Real.exp ((1 / 20 : ℝ) * z ^ 2) :=
            add_le_add (by simpa using h1) h2
        _ = (1 + absK) * Real.exp ((1 / 20 : ℝ) * z ^ 2) := by ring
    have hrpow_pos : 0 ≤ 1 + |z| ^ (((q + 2 : ℕ) : ℝ) * ((l' + 1 : ℕ) : ℝ)) := by positivity
    calc ‖iteratedDeriv (l' + 1) (fun z' ↦ Complex.exp (Complex.I * (ω : ℂ) *
            phiTilde ϕ X q x (m (x + beamWidth ϕ m ω x * z')))) z‖
        ≤ K (l' + 1) * ‖Complex.exp (g δ z)‖ *
            (1 + |z| ^ (((q + 2 : ℕ) : ℝ) * ((l' + 1 : ℕ) : ℝ))) := hk_bd
      _ ≤ K_max * ‖Complex.exp (g δ z)‖ *
            (1 + |z| ^ (((q + 2 : ℕ) : ℝ) * ((l' + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)) hrpow_pos
      _ ≤ K_max * (C₀ * Real.exp (-z ^ 2 / 4)) *
            (2 * ((1 + absK) * Real.exp ((1 / 20 : ℝ) * z ^ 2))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h0 hK_nonneg)
            (hrpow_le.trans (mul_le_mul_of_nonneg_left habs_le (by norm_num)))
            hrpow_pos (by positivity)
      _ = (K_max * C₀ * 2 * (1 + absK)) * (Real.exp (-z ^ 2 / 4) *
            Real.exp ((1 / 20 : ℝ) * z ^ 2)) := by ring
      _ = (K_max * C₀ * 2 * (1 + absK)) * Real.exp (-z ^ 2 / 5) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ C' * Real.exp (-z ^ 2 / 5) := by
          gcongr; exact le_max_right _ _

/-- **Amplitude and exponential phase derivative lemma**: under `(A1)`–`(A4)` and central-ray phase
assumptions, for `α > 0` small enough, `0 ≤ l ≤ p`, `c₂ ≤ ω`, and `|z| ≤ α / η(x)`:
1. `‖(d^l/dz^l) Ã_q(x, m(x + η z))‖ ≤ C`,
2. `‖(d^l/dz^l) exp(i ω φ̃_q(x, m(x + η z)))‖ ≤ C' exp(-z^2 / 5)`,
with constants `C, C' > 0` independent of `α ≤ α₀`, `l`, `ω`, `x`, and `z`. -/
theorem aux_k {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X)
    (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ α₀ > 0, ∃ C > 0, ∃ C' > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ l ≤ p, ∀ ω x z : ℝ, c₂ ≤ ω → |z| ≤ α / beamWidth ϕ m ω x →
        let η : ℝ := beamWidth ϕ m ω x
        ‖iteratedDeriv l (fun z' ↦ ATilde A X q ω x (m (x + η * z'))) z‖ ≤ C ∧
          ‖iteratedDeriv l (fun z' ↦
            Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + η * z')))) z‖ ≤
            C' * Real.exp (-z ^ 2 / 5) := by
  intro m
  obtain ⟨α₀, hα₀_pos, C', hC'_pos, hcexp⟩ := aux_k_cexp hA1 hA2 hA3 hA4 hCR hc2
  obtain ⟨C, hC_pos, hamp⟩ := aux_k_amplitude hA1 hA3 hA4 hc2 α₀
  exact ⟨α₀, hα₀_pos, C, hC_pos, C', hC'_pos, fun α hα hα_le l hl ω x z hω hz ↦
    ⟨hamp α hα hα_le l hl ω x z hω hz, hcexp α hα hα_le l hl ω x z hω hz⟩⟩

end AuxKSection

/-! ### 3. Main Discretization Error Estimate (`th_e2`) -/

section DiscretizationErrorMain

private lemma contDiff_aTildeTerm_s {Ak : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {n p qa : ℕ}
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak) (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hqan : qa + p ≤ n) (x : ℝ) :
    ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ ATildeTerm Ak X qa x s) := by
  have heq : (fun s : ℝ ↦ ATildeTerm Ak X qa x s) =
      fun s : ℝ ↦ ∑ j ∈ Finset.range (qa + 1),
        iteratedDeriv j (fun u ↦ Ak (u, s)) (X s) *
          (((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) := by
    ext s; rw [ATildeTerm_def]
  rw [heq]
  refine ContDiff.sum fun j hj ↦ ?_
  have hjqa : j ≤ qa := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hslice := contDiff_iteratedDeriv_fst_slice hAk_cd (by omega : j + p ≤ n)
  have h1 : ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ iteratedDeriv j (fun u ↦ Ak (u, s)) (X s)) :=
    hslice.comp ((hX_cd.of_le (by exact_mod_cast (Nat.le_succ p))).prodMk contDiff_id)
  have h2 : ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ ((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
      (hX_cd.of_le (by exact_mod_cast (Nat.le_succ p))))).pow j).div_const _)
  exact h1.mul h2

private lemma contDiff_phiTilde_s {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ) (hX_cd : ContDiff ℝ (p + 1 : ℕ) X) (x : ℝ) :
    ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ phiTilde ϕ X q x s) := by
  have heq : (fun s : ℝ ↦ phiTilde ϕ X q x s) =
      fun s : ℝ ↦ ∑ j ∈ Finset.range (q + 3),
        iteratedDeriv j (fun u ↦ ϕ (u, s)) (X s) *
          (((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) := by
    ext s; rw [phiTilde_def]
  rw [heq]
  refine ContDiff.sum fun j hj ↦ ?_
  have hjq : j ≤ q + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hslice := contDiff_iteratedDeriv_fst_slice hϕ_cd (by omega : j + p ≤ p + q + 4)
  have h1 : ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ iteratedDeriv j (fun u ↦ ϕ (u, s)) (X s)) :=
    hslice.comp ((hX_cd.of_le (by exact_mod_cast (Nat.le_succ p))).prodMk contDiff_id)
  have h2 : ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ ((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
      (hX_cd.of_le (by exact_mod_cast (Nat.le_succ p))))).pow j).div_const _)
  exact h1.mul h2

private lemma hasCompactSupport_cutoff_comp {X : ℝ → ℝ} {c₀X c₁X α : ℝ} {p : ℕ}
    (hA3 : AssumpA3 X c₀X c₁X) (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    {cutoff : ℝ → ℝ} (hA5 : AssumpA5 α cutoff) (x : ℝ) :
    HasCompactSupport (fun s : ℝ ↦ (cutoff (X s - x) : ℂ)) := by
  have hsupp_cut : HasCompactSupport cutoff := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Icc (-α) α)) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : α < |t| := by
      rcases hnot with h1 | h1
      · rw [abs_of_neg (by linarith [hA5.1])]
        linarith
      · exact lt_of_lt_of_le h1 (le_abs_self t)
    exact ht (hA5.2.2.2 t habs)
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2
  have h1 : HasCompactSupport (fun u : ℝ ↦ cutoff (u - x)) :=
    hsupp_cut.comp_isClosedEmbedding (Homeomorph.subRight x).isClosedEmbedding
  have h2 : HasCompactSupport (fun s : ℝ ↦ cutoff (X s - x)) :=
    h1.comp_isClosedEmbedding e.isClosedEmbedding
  exact h2.comp_left Complex.ofReal_zero

private lemma cutoff_deriv_bounds {α : ℝ} {cutoff : ℝ → ℝ} (hA5 : AssumpA5 α cutoff) (p : ℕ) :
    ∀ i : Fin (p + 1), ∃ B : ℝ, ∀ t : ℝ, |iteratedDeriv i.1 cutoff t| ≤ B := by
  intro i
  have hcont : Continuous (fun t : ℝ ↦ |iteratedDeriv i.1 cutoff t|) :=
    ((hA5.2.1.of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiff ℝ (p : ℕ) cutoff).continuous_iteratedDeriv i.1
        (by exact_mod_cast Nat.lt_succ_iff.mp i.2)).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max M 0, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ α
  · exact (hM ⟨t, abs_le.mp ht, rfl⟩).trans (le_max_left _ _)
  · have ht_gt : α < |t| := not_le.mp ht
    have hev : cutoff =ᶠ[𝓝 t] 0 := by
      have hopen : IsOpen {u : ℝ | α < |u|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht_gt] with u hu
      exact hA5.2.2.2 u hu
    have hid0 : iteratedDeriv i.1 cutoff t = 0 := by
      rw [hev.iteratedDeriv_eq i.1]
      simp
    rw [hid0, abs_zero]
    exact le_max_right _ _

private lemma th_e2_fourier_mode_bound
    {p : ℕ} {c₁X α η η_max C_nsp C_norm : ℝ}
    (hc1_pos : 0 < c₁X) (hη_pos : 0 < η) (hη_le : η ≤ η_max) (hCnsp_pos : 0 < C_nsp)
    {h : ℝ} (hh : 0 < h)
    {X m : ℝ → ℝ} (hm_cd : ContDiff ℝ (p + 1 : ℕ) m)
    (hm_inv : ∀ u : ℝ, X (m u) = u) (hX_inv : ∀ s : ℝ, m (X s) = s)
    (hm_deriv : ∀ u : ℝ, c₁X⁻¹ ≤ deriv m u)
    {cutoff : ℝ → ℝ} (hA5 : AssumpA5 α cutoff)
    (x : ℝ) {amp expPhase : ℝ → ℂ}
    {C_A C_E C_g B_cut_max B_m_max I_G : ℝ}
    (hamp_cd : ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ amp (m (x + η * z))))
    (hexp_cd : ContDiff ℝ (p : ℕ) (fun z : ℝ ↦ expPhase (m (x + η * z))))
    (hamp_bd : ∀ l ≤ p, ∀ z : ℝ, |z| ≤ α / η →
      ‖iteratedDeriv l (fun z' ↦ amp (m (x + η * z'))) z‖ ≤ C_A)
    (hexp_bd : ∀ l ≤ p, ∀ z : ℝ, |z| ≤ α / η →
      ‖iteratedDeriv l (fun z' ↦ expPhase (m (x + η * z'))) z‖ ≤ C_E * Real.exp (-z ^ 2 / 5))
    (hCA_nonneg : 0 ≤ C_A) (hCE_nonneg : 0 ≤ C_E)
    (hBcut_nonneg : 0 ≤ B_cut_max) (hBm_nonneg : 0 ≤ B_m_max)
    (hIG_int : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2 / 5)))
    (hIG_eq : I_G = ∫ z : ℝ, Real.exp (-z ^ 2 / 5))
    (hcut_bd : ∀ i ≤ p, ∀ u : ℝ,
      ‖iteratedDeriv i (fun t : ℝ ↦ (cutoff (η * t) : ℂ)) u‖ ≤ B_cut_max)
    (hm'_bd : ∀ i ≤ p, ∀ u : ℝ,
      ‖iteratedDeriv i (fun t : ℝ ↦ ((deriv m (x + η * t) : ℝ) : ℂ)) u‖ ≤ B_m_max)
    (hCg_eq : (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ((2 : ℝ) ^ p * B_cut_max * B_m_max) * C_A) * C_E =
      C_g)
    (hCnorm_eq : ((p + 1 : ℕ) : ℝ) * C_g * I_G = C_norm)
    (hnsp : ∀ (sgn : Bool) (g : ℝ → ℂ), ContDiff ℝ p g →
      (∀ k ≤ p, Integrable (iteratedDeriv k g)) →
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ η_max →
        ‖∫ z : ℝ, g z * Complex.exp ((if sgn then -Complex.I else Complex.I) *
            ((2 * Real.pi * m (δ * z) : ℝ) : ℂ) / (ε : ℂ))‖ ≤
          C_nsp * (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖) * (ε / δ) ^ p)
    (k : {k : ℤ // k ≠ 0}) :
    ‖∫ s : ℝ, ((cutoff (X s - x) : ℂ) * amp s * expPhase s) *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ))‖ ≤
      (C_nsp * C_norm * η * (h / η) ^ p) * |(k.1 : ℝ)| ^ (-(p : ℝ)) := by
  let g₁ : ℝ → ℂ := fun z ↦ (cutoff (η * z) : ℂ)
  let g₂ : ℝ → ℂ := fun z ↦ amp (m (x + η * z))
  let g₃ : ℝ → ℂ := fun z ↦ expPhase (m (x + η * z))
  let g₄ : ℝ → ℂ := fun z ↦ ((deriv m (x + η * z) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun z ↦ g₁ z * g₂ z * g₃ z * g₄ z
  have hg₁_cd : ContDiff ℝ (p : ℕ) g₁ :=
    Complex.ofRealCLM.contDiff.comp
      (((hA5.2.1.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (p : ℕ) cutoff)).comp
        (contDiff_const.mul contDiff_id))
  have hg₄_cd : ContDiff ℝ (p : ℕ) g₄ :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_deriv_of_succ hm_cd).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hg_cd : ContDiff ℝ (p : ℕ) g := ((hg₁_cd.mul hamp_cd).mul hexp_cd).mul hg₄_cd
  have hg_bd : ∀ l ≤ p, ∀ z : ℝ, ‖iteratedDeriv l g z‖ ≤ C_g * Real.exp (-z ^ 2 / 5) := by
    intro l hl z
    by_cases hz : |z| ≤ α / η
    · have hg_reord : g = fun z' ↦ ((g₁ z' * g₄ z') * g₂ z') * g₃ z' := by
        ext z'; dsimp only [g]; ring
      rw [hg_reord]
      have h14 : ∀ i ≤ l, ‖iteratedDeriv i (fun t ↦ g₁ t * g₄ t) z‖ ≤
          (2 : ℝ) ^ p * B_cut_max * B_m_max := fun i hi ↦ by
        have hstep := norm_iteratedDeriv_prod_le
          (hg₁_cd.of_le (by exact_mod_cast hi.trans hl))
          (hg₄_cd.of_le (by exact_mod_cast hi.trans hl)) hBcut_nonneg
          (fun r hr ↦ hcut_bd r (hr.trans (hi.trans hl)) z)
          (B₂ := B_m_max) (W := 1)
          (fun r hr ↦ by rw [mul_one]; exact hm'_bd r (hr.trans (hi.trans hl)) z)
        rw [mul_one] at hstep
        have h2ip : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) (hi.trans hl)
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2ip hBcut_nonneg) hBm_nonneg)
      have h142 : ∀ i ≤ l, ‖iteratedDeriv i (fun t ↦ (g₁ t * g₄ t) * g₂ t) z‖ ≤
          (2 : ℝ) ^ p * ((2 : ℝ) ^ p * B_cut_max * B_m_max) * C_A := fun i hi ↦ by
        have hstep := norm_iteratedDeriv_prod_le
          ((hg₁_cd.mul hg₄_cd).of_le (by exact_mod_cast hi.trans hl))
          (hamp_cd.of_le (by exact_mod_cast hi.trans hl)) (by positivity)
          (fun r hr ↦ h14 r (hr.trans hi))
          (B₂ := C_A) (W := 1)
          (fun r hr ↦ by rw [mul_one]; exact hamp_bd r (hr.trans (hi.trans hl)) z hz)
        rw [mul_one] at hstep
        have h2ip : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) (hi.trans hl)
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2ip (by positivity)) hCA_nonneg)
      have htot := norm_iteratedDeriv_prod_le
        (((hg₁_cd.mul hg₄_cd).mul hamp_cd).of_le (by exact_mod_cast hl))
        (hexp_cd.of_le (by exact_mod_cast hl)) (by positivity) h142
        (B₂ := C_E) (W := Real.exp (-z ^ 2 / 5))
        (fun i hi ↦ hexp_bd i (hi.trans hl) z hz)
      have h2lp : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hl
      refine htot.trans ?_
      rw [← hCg_eq]
      gcongr
    · have hz_gt : α / η < |z| := not_le.mp hz
      have hev : g =ᶠ[𝓝 z] 0 := by
        have hopen : IsOpen {w : ℝ | α / η < |w|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hz_gt] with w hw
        have hαw : α < |η * w| := by
          rw [abs_mul, abs_of_pos hη_pos]
          exact (div_lt_iff₀' hη_pos).mp hw
        simp [g, g₁, hA5.2.2.2 (η * w) hαw]
      have hid0 : iteratedDeriv l g z = 0 := by rw [hev.iteratedDeriv_eq l]; simp
      rw [hid0, norm_zero]
      have hCg_nonneg : 0 ≤ C_g := by rw [← hCg_eq]; positivity
      positivity
  have hg_int : ∀ l ≤ p, Integrable (iteratedDeriv l g) := fun l hl ↦ by
    refine Integrable.mono' (hIG_int.const_mul C_g)
      ((hg_cd.continuous_iteratedDeriv l (by exact_mod_cast hl)).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (hg_bd l hl)
  have hsum_int : ∑ l ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv l g z‖ ≤ C_norm := by
    calc ∑ l ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv l g z‖
        ≤ ∑ _l ∈ Finset.range (p + 1), (C_g * I_G) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hlp : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          calc ∫ z : ℝ, ‖iteratedDeriv l g z‖
              ≤ ∫ z : ℝ, C_g * Real.exp (-z ^ 2 / 5) :=
                integral_mono (hg_int l hlp).norm (hIG_int.const_mul C_g) (hg_bd l hlp)
            _ = C_g * I_G := by rw [MeasureTheory.integral_const_mul C_g, hIG_eq]
      _ = C_norm := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hCnorm_eq]; ring
  let Φ : ℝ → ℝ := fun z ↦ m (x + η * z)
  have hΦ_deriv : ∀ z : ℝ, HasDerivAt Φ (η * deriv m (x + η * z)) z := fun z ↦ by
    have hm_d := ((hm_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p))
      (x + η * z)).hasDerivAt
    have haff : HasDerivAt (fun t : ℝ ↦ x + η * t) η z := by
      simpa [mul_one] using (hasDerivAt_const z x).fun_add ((hasDerivAt_id z).const_mul η)
    exact (hm_d.comp z haff).congr_deriv (mul_comm _ _)
  have hΦ_inj : InjOn Φ Set.univ := fun z₁ _ z₂ _ hz_eq ↦ by
    have h1 := congrArg X hz_eq
    dsimp only [Φ] at h1
    rw [hm_inv, hm_inv] at h1
    exact mul_left_cancel₀ hη_pos.ne' (add_left_cancel h1)
  have hΦ_img : Φ '' Set.univ = Set.univ := by
    ext s
    refine ⟨fun _ ↦ Set.mem_univ s, fun _ ↦ ⟨(X s - x) / η, Set.mem_univ _, ?_⟩⟩
    dsimp only [Φ]
    rw [mul_div_cancel₀ _ hη_pos.ne', add_sub_cancel]
    exact hX_inv s
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun z _ ↦ (hΦ_deriv z).hasDerivWithinAt) hΦ_inj
    (fun s ↦ ((cutoff (X s - x) : ℂ) * amp s * expPhase s) *
      Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ)))
  rw [hΦ_img, setIntegral_univ, setIntegral_univ] at hcov
  have hFk_eq1 :
      (∫ s : ℝ, ((cutoff (X s - x) : ℂ) * amp s * expPhase s) *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ))) =
      (η : ℂ) * ∫ z : ℝ, g z * Complex.exp (-2 * Real.pi * Complex.I *
        (m (x + η * z) : ℂ) * (k.1 : ℂ) / (h : ℂ)) := by
    rw [hcov, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hdm_pos : 0 < deriv m (x + η * z) := (inv_pos.mpr hc1_pos).trans_le (hm_deriv _)
    have habs : |η * deriv m (x + η * z)| = η * deriv m (x + η * z) :=
      abs_of_pos (mul_pos hη_pos hdm_pos)
    dsimp only
    rw [habs, Complex.real_smul]
    have hX_sub : X (m (x + η * z)) - x = η * z := by rw [hm_inv]; ring
    dsimp only [g, g₁, g₂, g₃, g₄, Φ]
    rw [hX_sub]
    push_cast
    ring
  let gtilde : ℝ → ℂ := fun u ↦ g (u - x / η)
  have hgtilde_cd : ContDiff ℝ (p : ℕ) gtilde :=
    hg_cd.comp (contDiff_id.sub contDiff_const)
  have hgtilde_int : ∀ l ≤ p, Integrable (iteratedDeriv l gtilde) := fun l hl ↦ by
    have heq : iteratedDeriv l gtilde = fun u ↦ iteratedDeriv l g (u - x / η) := by
      ext u; exact congrFun (iteratedDeriv_comp_sub_const l g (x / η)) u
    rw [heq]
    exact (hg_int l hl).comp_sub_right (x / η)
  have hsum_gtilde : ∑ l ∈ Finset.range (p + 1), ∫ u : ℝ, ‖iteratedDeriv l gtilde u‖ =
      ∑ l ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv l g z‖ := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have heq : (fun u : ℝ ↦ ‖iteratedDeriv l gtilde u‖) =
        fun u ↦ ‖iteratedDeriv l g (u - x / η)‖ := by
      ext u; rw [congrFun (iteratedDeriv_comp_sub_const l g (x / η)) u]
    rw [heq]
    exact integral_sub_right_eq_self (fun z ↦ ‖iteratedDeriv l g z‖) (x / η)
  have hk_ne_r : (k.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr k.2
  have hk_abs_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr hk_ne_r
  let sgn : Bool := decide (0 < k.1)
  let ε : ℝ := h / |(k.1 : ℝ)|
  have hε_pos : 0 < ε := div_pos hh hk_abs_pos
  have hshift_int :
      (∫ z : ℝ, g z * Complex.exp (-2 * Real.pi * Complex.I * (m (x + η * z) : ℂ) *
          (k.1 : ℂ) / (h : ℂ))) =
      ∫ u : ℝ, gtilde u * Complex.exp ((if sgn then -Complex.I else Complex.I) *
        ((2 * Real.pi * m (η * u) : ℝ) : ℂ) / (ε : ℂ)) := by
    rw [← integral_sub_right_eq_self (fun z ↦ g z *
      Complex.exp (-2 * Real.pi * Complex.I * (m (x + η * z) : ℂ) *
        (k.1 : ℂ) / (h : ℂ))) (x / η)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have harg : x + η * (u - x / η) = η * u := by field_simp [hη_pos.ne']; ring
    dsimp only
    rw [harg]
    congr 2
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    dsimp only [ε, sgn]
    by_cases hk0 : 0 < k.1
    · have hkr : |(k.1 : ℝ)| = (k.1 : ℝ) := abs_of_pos (Int.cast_pos.mpr hk0)
      simp only [decide_eq_true hk0, ↓reduceIte, hkr]
      push_cast
      field_simp [hh_ne]
    · have hklt : k.1 < 0 := lt_of_le_of_ne (not_lt.mp hk0) k.2
      have hkr : |(k.1 : ℝ)| = -(k.1 : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hklt)
      simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte, hkr]
      push_cast
      field_simp [hh_ne]
  rw [hFk_eq1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos, hshift_int]
  have h_est := hnsp sgn gtilde hgtilde_cd hgtilde_int ε η hε_pos hη_pos hη_le
  rw [hsum_gtilde] at h_est
  have hpow_ε : (ε / η) ^ p = (h / η) ^ p * |(k.1 : ℝ)| ^ (-(p : ℝ)) := by
    have heq : ε / η = (h / η) * |(k.1 : ℝ)|⁻¹ := by dsimp only [ε]; ring
    rw [heq, mul_pow, inv_pow, Real.rpow_neg hk_abs_pos.le, Real.rpow_natCast]
  calc η * ‖∫ u : ℝ, gtilde u * Complex.exp ((if sgn then -Complex.I else Complex.I) *
          ((2 * Real.pi * m (η * u) : ℝ) : ℂ) / (ε : ℂ))‖
      ≤ η * (C_nsp * (∑ l ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv l g z‖) *
          (ε / η) ^ p) := mul_le_mul_of_nonneg_left h_est hη_pos.le
    _ ≤ η * (C_nsp * C_norm * (ε / η) ^ p) := by gcongr
    _ = (C_nsp * C_norm * η * (h / η) ^ p) * |(k.1 : ℝ)| ^ (-(p : ℝ)) := by
        rw [hpow_ε]; ring

/-- **Discretization error theorem**: under `(A1)`–`(A5)` and central-ray phase assumptions, for
`α > 0` small enough there is a constant `C > 0` independent of `ω`, `h`, and `x` such that for all
`ω ≥ c₂` and `h > 0`, `‖E^D(x)‖ ≤ C * (h / η(x))^p`. -/
theorem th_e2 {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X)
    (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C > 0, ∀ ω h x : ℝ, c₂ ≤ ω → 0 < h →
        ‖discError A ϕ X cutoff q ω h x‖ ≤ C * (h / beamWidth ϕ m ω x) ^ p := by
  intro m
  have hp : 2 ≤ p := hA1.1
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  obtain ⟨hm_cd, hm_inv, hm_deriv, hm_bd⟩ :=
    bounded_iteratedDeriv_inv_symm hA3 hA1.2.2.2.1 hA1.2.2.2.2
  obtain ⟨α₀, hα₀_pos, C_A, hCA_pos, C_E, hCE_pos, haux⟩ :=
    aux_k hA1 hA2 hA3 hA4 hCR hc2
  have hc1_pos : 0 < c₁X := hA3.1.trans_le ((hA3.2 0).1.trans (hA3.2 0).2)
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let ψ : ℝ → ℝ := fun u ↦ 2 * Real.pi * m u
  have hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ := contDiff_const.mul hm_cd
  have hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ u : ℝ, |iteratedDeriv k (deriv ψ) u| ≤ B := fun k hk ↦ by
    obtain ⟨B, hB⟩ := hm_bd (k + 1) (by omega) (by omega)
    refine ⟨2 * Real.pi * max B 0, fun u ↦ ?_⟩
    have hderiv_ψ : deriv ψ = fun v ↦ 2 * Real.pi * deriv m v := by
      ext v
      exact deriv_const_mul (2 * Real.pi)
        ((hm_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)) v)
    rw [hderiv_ψ, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left ((hB u).trans (le_max_left _ _)) (by positivity)
  have hψ_pos : ∀ u : ℝ, 2 * Real.pi * c₁X⁻¹ ≤ deriv ψ u := fun u ↦ by
    have hd : deriv ψ u = 2 * Real.pi * deriv m u :=
      deriv_const_mul (2 * Real.pi)
        ((hm_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)) u)
    rw [hd]
    exact mul_le_mul_of_nonneg_left (hm_deriv u).1 (by positivity)
  obtain ⟨C_nsp, hCnsp_pos, hnsp⟩ := lem3_of_contDiff_sgn p ψ (2 * Real.pi * c₁X⁻¹) η_max
    (by positivity) hη_max_pos hψ_cd hψ_bd hψ_pos
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  choose Bcut hBcut using cutoff_deriv_bounds hA5 p
  let M_η : ℝ := max 1 η_max
  let B_cut_max : ℝ := ∑ i : Fin (p + 1), M_η ^ p * max (Bcut i) 0
  have hBcut_nonneg : 0 ≤ B_cut_max := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hm_bd' : ∀ i : Fin (p + 1), ∃ B : ℝ, ∀ u : ℝ, |iteratedDeriv (i.1 + 1) m u| ≤ B :=
    fun i ↦ hm_bd (i.1 + 1) (by omega) (by omega)
  choose Bm' hBm' using hm_bd'
  let B_m_max : ℝ := ∑ i : Fin (p + 1), M_η ^ p * max (Bm' i) 0
  have hBm_nonneg : 0 ≤ B_m_max := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C_g : ℝ := (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ((2 : ℝ) ^ p * B_cut_max * B_m_max) * C_A) * C_E
  let I_G : ℝ := ∫ z : ℝ, Real.exp (-z ^ 2 / 5)
  have hIG_int : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2 / 5)) := by
    convert integrable_abs_pow_mul_exp_neg_sq 0 (by norm_num : (0 : ℝ) < 1 / 5) using 2
    simp only [pow_zero, one_mul]
    ring_nf
  have hS_sum : Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (-(p : ℝ))) :=
    (Real.summable_abs_int_rpow (by exact_mod_cast (by omega : 1 < p))).comp_injective
      Subtype.val_injective
  let S_p : ℝ := ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (-(p : ℝ))
  let C_norm : ℝ := ((p + 1 : ℕ) : ℝ) * C_g * I_G
  let C : ℝ := (Real.sqrt c₀φ)⁻¹ * C_nsp * C_norm * S_p + 1
  refine ⟨C, by positivity, fun ω h x hω hh ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  let f : ℝ → ℂ := fun s ↦ (cutoff (X s - x) : ℂ) * ATilde A X q ω x s *
    Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)
  have hf_cd : ContDiff ℝ (p : ℕ) f := by
    have h1 : ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ (cutoff (X s - x) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (((hA5.2.1.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (p : ℕ) cutoff)).comp
          ((hA1.2.2.2.1.of_le (by exact_mod_cast (Nat.le_succ p))).sub contDiff_const))
    have h2 : ContDiff ℝ (p : ℕ) (fun s : ℝ ↦ ATilde A X q ω x s) := by
      have heq : (fun s : ℝ ↦ ATilde A X q ω x s) = fun s ↦ ∑ k ∈ Finset.range (q / 2 + 1),
          ATildeTerm (A k) X (q - 2 * k) x s * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) := by
        ext s; rw [ATilde_def]
      rw [heq]
      refine ContDiff.sum fun k hk ↦ ?_
      have hkq : k ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h2k : 2 * k ≤ q := by omega
      exact (contDiff_aTildeTerm_s (hA1.2.1 k hkq).1 hA1.2.2.2.1 (by omega) x).mul contDiff_const
    have h3 : ContDiff ℝ (p : ℕ)
        (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_phiTilde_s hA1.2.2.1 hA1.2.2.2.1 x))
    exact (h1.mul h2).mul h3
  have hf_supp : HasCompactSupport f :=
    (hasCompactSupport_cutoff_comp hA3 hA1.2.2.2.1 hA5 x).mul_right.mul_right
  have hdisc_eq : discError A ϕ X cutoff q ω h x =
      -(Real.sqrt ω : ℂ) * ∑' k : {k : ℤ // k ≠ 0}, ∫ s : ℝ, f s *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ)) := by
    rw [discError_def, uTildeSup_def, uTildeDisc_def]
    have hps := integral_sub_mul_tsum_of_compact_contDiff
      (hf_cd.of_le (by exact_mod_cast hp)) hf_supp hh
    change (Real.sqrt ω : ℂ) * (∫ s : ℝ, f s) -
        (Real.sqrt ω : ℂ) * (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h) = _
    calc (Real.sqrt ω : ℂ) * (∫ s : ℝ, f s) -
          (Real.sqrt ω : ℂ) * (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h)
        = (Real.sqrt ω : ℂ) * ((∫ s : ℝ, f s) - (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h)) := by ring
      _ = (Real.sqrt ω : ℂ) * (- ∑' k : {k : ℤ // k ≠ 0}, ∫ s : ℝ, f s *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ))) := by rw [hps]
      _ = _ := by ring
  have hcut_it : ∀ (i : ℕ) (v : ℝ), iteratedDeriv i (fun s : ℝ ↦ (cutoff s : ℂ)) v =
      ((iteratedDeriv i cutoff v : ℝ) : ℂ) := fun i v ↦ by
    induction i generalizing v with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
      have hcd_i1 : ContDiff ℝ (i + 1 : ℕ) cutoff :=
        hA5.2.1.of_le (WithTop.coe_le_coe.mpr le_top)
      have hc1 : DifferentiableAt ℝ (iteratedDeriv i cutoff) v :=
        (hcd_i1.differentiable_iteratedDeriv i (by exact_mod_cast Nat.lt_succ_self i)) v
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hc1.hasDerivAt).deriv
  have hcut_bd' : ∀ i ≤ p, ∀ u : ℝ,
      ‖iteratedDeriv i (fun t : ℝ ↦ (cutoff (η * t) : ℂ)) u‖ ≤ B_cut_max := fun i hi u ↦ by
    have hcut_cd : ContDiff ℝ (i : ℕ) (fun t : ℝ ↦ (cutoff t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (hA5.2.1.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (i : ℕ) cutoff)
    have heq_g1 : (fun t : ℝ ↦ (cutoff (η * t) : ℂ)) =
        fun t ↦ (fun s : ℝ ↦ (cutoff s : ℂ)) (η * t) := rfl
    have hsmul := congrFun (iteratedDeriv_comp_const_smul hcut_cd η) u
    rw [heq_g1, hsmul, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hη_pos i), hcut_it, Complex.norm_real, Real.norm_eq_abs]
    have hηi : η ^ i ≤ M_η ^ p :=
      (pow_le_pow_left₀ hη_pos.le (hη_le.trans (le_max_right _ _)) i).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi)
    have hbi : |iteratedDeriv i cutoff (η * u)| ≤ max (Bcut ⟨i, Nat.lt_succ_of_le hi⟩) 0 :=
      (hBcut ⟨i, Nat.lt_succ_of_le hi⟩ (η * u)).trans (le_max_left _ _)
    calc η ^ i * |iteratedDeriv i cutoff (η * u)|
        ≤ M_η ^ p * max (Bcut ⟨i, Nat.lt_succ_of_le hi⟩) 0 := mul_le_mul hηi hbi (abs_nonneg _)
          (by positivity)
      _ ≤ B_cut_max := Finset.single_le_sum
          (f := fun j : Fin (p + 1) ↦ M_η ^ p * max (Bcut j) 0)
          (fun j _ ↦ by positivity)
          (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (p + 1)))
  have hm'_it : ∀ j ≤ p, ∀ v : ℝ, iteratedDeriv j (fun s : ℝ ↦ ((deriv m s : ℝ) : ℂ)) v =
      ((iteratedDeriv (j + 1) m v : ℝ) : ℂ) := fun j hj v ↦ by
    rw [iteratedDeriv_succ']
    induction j generalizing v with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, funext (ih (by omega))]
      have hc1 : DifferentiableAt ℝ (iteratedDeriv j (deriv m)) v :=
        ((contDiff_deriv_of_succ hm_cd).differentiable_iteratedDeriv j
          (by exact_mod_cast (by omega : j < p))) v
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hc1.hasDerivAt).deriv
  have hm'_bd' : ∀ i ≤ p, ∀ u : ℝ,
      ‖iteratedDeriv i (fun t : ℝ ↦ ((deriv m (x + η * t) : ℝ) : ℂ)) u‖ ≤ B_m_max :=
    fun i hi u ↦ by
      have hm'_cd : ContDiff ℝ (i : ℕ) (fun t : ℝ ↦ ((deriv m t : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((contDiff_deriv_of_succ hm_cd).of_le
            (by exact_mod_cast hi : ((i : ℕ) : WithTop ℕ∞) ≤ (p : ℕ)))
      have heq_g4 : (fun t : ℝ ↦ ((deriv m (x + η * t) : ℝ) : ℂ)) =
          fun t ↦ (fun s : ℝ ↦ ((deriv m s : ℝ) : ℂ)) (x + η * t) := rfl
      have haff := iteratedDeriv_comp_affine hm'_cd x η u
      rw [heq_g4, haff, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hη_pos i), hm'_it i hi, Complex.norm_real, Real.norm_eq_abs]
      have hηi : η ^ i ≤ M_η ^ p :=
        (pow_le_pow_left₀ hη_pos.le (hη_le.trans (le_max_right _ _)) i).trans
          (pow_le_pow_right₀ (le_max_left _ _) hi)
      have hbi : |iteratedDeriv (i + 1) m (x + η * u)| ≤
          max (Bm' ⟨i, Nat.lt_succ_of_le hi⟩) 0 :=
        (hBm' ⟨i, Nat.lt_succ_of_le hi⟩ (x + η * u)).trans (le_max_left _ _)
      calc η ^ i * |iteratedDeriv (i + 1) m (x + η * u)|
          ≤ M_η ^ p * max (Bm' ⟨i, Nat.lt_succ_of_le hi⟩) 0 := mul_le_mul hηi hbi (abs_nonneg _)
            (by positivity)
        _ ≤ B_m_max := Finset.single_le_sum
            (f := fun j : Fin (p + 1) ↦ M_η ^ p * max (Bm' j) 0)
            (fun j _ ↦ by positivity)
            (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (p + 1)))
  let F_k : {k : ℤ // k ≠ 0} → ℂ := fun k ↦
    ∫ s : ℝ, f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ))
  have hFk_bd : ∀ k : {k : ℤ // k ≠ 0},
      ‖F_k k‖ ≤ (C_nsp * C_norm * η * (h / η) ^ p) * |(k.1 : ℝ)| ^ (-(p : ℝ)) := fun k ↦
    th_e2_fourier_mode_bound hc1_pos hη_pos hη_le hCnsp_pos hh hm_cd
      hm_inv (fun s ↦ e.symm_apply_apply s) (fun u ↦ (hm_deriv u).1) hA5 x
      (contDiff_ATilde_shift hA1 hA3 ω x η)
      (Complex.contDiff_exp.comp (contDiff_const.mul
        (contDiff_phiTilde_shift hA1.2.2.1 hA2 hm_inv hm_cd hm_bd x η)))
      (fun l hl z hz ↦ (haux α hα hα_le l hl ω x z hω hz).1)
      (fun l hl z hz ↦ (haux α hα hα_le l hl ω x z hω hz).2)
      hCA_pos.le hCE_pos.le hBcut_nonneg hBm_nonneg hIG_int rfl hcut_bd' hm'_bd' rfl rfl hnsp k
  have hFk_sum : Summable F_k :=
    Summable.of_norm_bounded (hS_sum.mul_left (C_nsp * C_norm * η * (h / η) ^ p)) hFk_bd
  have htsum_bd : ‖∑' k : {k : ℤ // k ≠ 0}, F_k k‖ ≤
      (C_nsp * C_norm * η * (h / η) ^ p) * S_p := by
    calc ‖∑' k : {k : ℤ // k ≠ 0}, F_k k‖
        ≤ ∑' k : {k : ℤ // k ≠ 0}, ‖F_k k‖ := norm_tsum_le_tsum_norm hFk_sum.norm
      _ ≤ ∑' k : {k : ℤ // k ≠ 0},
            (C_nsp * C_norm * η * (h / η) ^ p) * |(k.1 : ℝ)| ^ (-(p : ℝ)) :=
          hFk_sum.norm.tsum_le_tsum hFk_bd (hS_sum.mul_left _)
      _ = (C_nsp * C_norm * η * (h / η) ^ p) * S_p := tsum_mul_left
  have hsqrt_η : Real.sqrt ω * η ≤ (Real.sqrt c₀φ)⁻¹ := by
    rw [show η = beamWidth ϕ m ω x from rfl, beamWidth_def,
      Real.sqrt_mul hω_pos.le (imPhiXX ϕ m x), mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hω_pos).ne', one_mul]
    exact inv_anti₀ (Real.sqrt_pos.mpr hA4.1) (Real.sqrt_le_sqrt him_bounds.1)
  have hS_p_nonneg : 0 ≤ S_p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc ‖discError A ϕ X cutoff q ω h x‖
      = ‖-(Real.sqrt ω : ℂ) * ∑' k : {k : ℤ // k ≠ 0}, F_k k‖ := by rw [hdisc_eq]
    _ = Real.sqrt ω * ‖∑' k : {k : ℤ // k ≠ 0}, F_k k‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg ω)]
    _ ≤ Real.sqrt ω * ((C_nsp * C_norm * η * (h / η) ^ p) * S_p) :=
        mul_le_mul_of_nonneg_left htsum_bd (Real.sqrt_nonneg ω)
    _ = (Real.sqrt ω * η) * C_nsp * C_norm * S_p * (h / η) ^ p := by ring
    _ ≤ ((Real.sqrt c₀φ)⁻¹ * C_nsp * C_norm * S_p) * (h / η) ^ p := by gcongr
    _ ≤ C * (h / beamWidth ϕ m ω x) ^ p := by
        dsimp only [C]
        gcongr
        linarith

end DiscretizationErrorMain

end Papers.arxiv_0908_3416
