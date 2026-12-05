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
public import Papers.arxiv_0908_3416.TaylorAsymptotic
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs
public import Papers.arxiv_0908_3416.TaylorReduction

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Full Taylor Expansion Error (`th_e1`) for Gaussian Beam Superposition

Formalization of the full WKBJ superposition Taylor error decomposition, parity invariance,
asymptotic leading-order expansion, and $O(\omega^{-q^*/2})$ uniform bound (`th_e1`) in
Section 4.1 of Motamed and Runborg (2010), building on `TaylorReduction.lean` and
`TaylorAsymptotic.lean`.

## Main declarations

* `Papers.«arxiv-0908.3416».taylorError_eq_sum_barTaylorError`: decomposition of $E^T$ into
  WKBJ single-term errors $\bar{E}^T_k$.
* `Papers.«arxiv-0908.3416».qStar_two_mul_add_one`: parity invariance $q^*(2k+1) = q^*(2k)$.
* `Papers.«arxiv-0908.3416».th_e1_asymptotic`: asymptotic leading-order expansion
  $\|E^T - C^*(x) \omega^{1/2} \eta^{q^*+1}\| \le C \omega^{1/2} \eta^{q^*+2}$.
* `Papers.«arxiv-0908.3416».th_e1`: full Taylor expansion error bound
  $\|E^T\| \le C \omega^{-q^*/2}$.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1):
  * Eq. (26): `taylorError_eq_sum_barTaylorError`.
  * Remark 2: `qStar_two_mul_add_one`.
  * Eqs. (38), (39), and (22): `th_e1_asymptotic`, `th_e1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Nat Real Topology

section FullTaylorError

private lemma integral_range_sum {μ : Measure ℝ} (N : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k < N, Integrable (f k) μ) :
    ∫ s : ℝ, (∑ k ∈ Finset.range N, f k s) ∂μ = ∑ k ∈ Finset.range N, ∫ s : ℝ, f k s ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hint : Integrable (fun s ↦ ∑ k ∈ Finset.range N, f k s) μ := by
      clear ih
      induction N with
      | zero => simp
      | succ M ihM =>
        simp_rw [Finset.sum_range_succ]
        exact (ihM (fun k hk ↦ hf k (by omega))).add (hf M (by omega))
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hint (hf N (Nat.lt_succ_self N)), ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))]

/-- Decomposition of `taylorError` into a weighted sum of single-term errors `barTaylorError`. -/
theorem taylorError_eq_sum_barTaylorError {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ}
    {X cutoff : ℝ → ℝ} {p q : ℕ} {c₀X c₁X α : ℝ}
    (hA1 : AssumpA1 A ϕ X p q) (hA3 : AssumpA3 X c₀X c₁X)
    (hA5 : AssumpA5 α cutoff) (ω x : ℝ) :
    taylorError A ϕ X cutoff q ω x =
      ∑ k ∈ Finset.range (q / 2 + 1),
        (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) *
          barTaylorError (A k) ϕ X cutoff q (q - 2 * k) ω x := by
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  let m : ℝ → ℝ := e.symm
  obtain ⟨hm_cd, hm_inv, _, _⟩ := bounded_iteratedDeriv_inv_symm hA3 hA1.2.2.2.1 hA1.2.2.2.2
  let S_s : Set ℝ := {s : ℝ | |X s - x| ≤ α}
  have hSs_eq : S_s = m '' Icc (x - α) (x + α) := by
    ext s
    constructor
    · intro hs
      change |X s - x| ≤ α at hs
      refine ⟨X s, ?_, e.symm_apply_apply s⟩
      have := abs_le.mp hs
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨u, hu, rfl⟩
      change |X (m u) - x| ≤ α
      rw [hm_inv u, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hSs_comp : IsCompact S_s := hSs_eq ▸ isCompact_Icc.image hm_cd.continuous
  have hX_cont : Continuous X := hA1.2.2.2.1.continuous
  have hcut_cont : Continuous (fun s : ℝ ↦ (cutoff (X s - x) : ℂ)) :=
    Complex.continuous_ofReal.comp (hA5.2.1.continuous.comp (hX_cont.sub continuous_const))
  have hphi_cont : Continuous (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (hA1.2.2.1.continuous.comp (continuous_const.prodMk continuous_id)))
  have hphiT_cont : Continuous
      (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (continuous_phiTilde hA1.2.2.1 (by omega) hX_cont x))
  let term : ℕ → ℝ → ℂ := fun k s ↦ (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) *
    ((cutoff (X s - x) : ℂ) *
      (A k (x, s) * Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s)) -
        ATildeTerm (A k) X (q - 2 * k) x s *
          Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)))
  let g_u : ℝ → ℂ := fun s ↦ (cutoff (X s - x) : ℂ) * AExact A q ω x s *
    Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s))
  let g_t : ℝ → ℂ := fun s ↦ (cutoff (X s - x) : ℂ) * ATilde A X q ω x s *
    Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)
  have hterm_int : ∀ k < q / 2 + 1, IntegrableOn (term k) S_s := fun k hk ↦ by
    have hkq : k ≤ q / 2 := Nat.lt_succ_iff.mp hk
    have hAk := hA1.2.1 k hkq
    have h2k : q - 2 * k ≤ p + q + 2 - 2 * k := by omega
    have hAk_cont : Continuous (fun s : ℝ ↦ A k (x, s)) :=
      hAk.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hAT_cont : Continuous (fun s : ℝ ↦ ATildeTerm (A k) X (q - 2 * k) x s) :=
      continuous_ATildeTerm hAk.1 h2k hX_cont x
    exact (continuous_const.mul (hcut_cont.mul ((hAk_cont.mul hphi_cont).sub
      (hAT_cont.mul hphiT_cont)))).continuousOn.integrableOn_compact hSs_comp
  have hgu_cont : Continuous g_u := by
    have hAE : Continuous (fun s : ℝ ↦ AExact A q ω x s) := by
      simp_rw [AExact_def]
      refine continuous_range_sum (q / 2 + 1) _ fun k hk ↦ ?_
      have hkq : k ≤ q / 2 := Nat.lt_succ_iff.mp (by omega)
      exact ((hA1.2.1 k hkq).1.continuous.comp
        (continuous_const.prodMk continuous_id)).mul continuous_const
    exact (hcut_cont.mul hAE).mul hphi_cont
  have hgt_cont : Continuous g_t := by
    have hAT : Continuous (fun s : ℝ ↦ ATilde A X q ω x s) := by
      simp_rw [ATilde_def]
      refine continuous_range_sum (q / 2 + 1) _ fun k hk ↦ ?_
      have hkq : k ≤ q / 2 := Nat.lt_succ_iff.mp (by omega)
      have h2k : q - 2 * k ≤ p + q + 2 - 2 * k := by omega
      exact (continuous_ATildeTerm (hA1.2.1 k hkq).1 h2k hX_cont x).mul continuous_const
    exact (hcut_cont.mul hAT).mul hphiT_cont
  have hgu_int : IntegrableOn g_u S_s := hgu_cont.continuousOn.integrableOn_compact hSs_comp
  have hgt_int : IntegrableOn g_t S_s := hgt_cont.continuousOn.integrableOn_compact hSs_comp
  have hgu_zero : ∀ s ∉ S_s, g_u s = 0 := fun s hs ↦ by
    simp [g_u, hA5.2.2.2 _ (not_le.mp hs)]
  have hgt_zero : ∀ s ∉ S_s, g_t s = 0 := fun s hs ↦ by
    simp [g_t, hA5.2.2.2 _ (not_le.mp hs)]
  have hbar_set : ∀ k : ℕ, (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) *
      barTaylorError (A k) ϕ X cutoff q (q - 2 * k) ω x =
      (Real.sqrt ω : ℂ) * ∫ s in S_s, term k s := fun k ↦ by
    let f_k : ℝ → ℂ := fun s ↦ (cutoff (X s - x) : ℂ) *
      (A k (x, s) * Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s)) -
        ATildeTerm (A k) X (q - 2 * k) x s *
          Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s))
    have hfk_zero : ∀ s ∉ S_s, f_k s = 0 := fun s hs ↦ by
      simp [f_k, hA5.2.2.2 _ (not_le.mp hs)]
    rw [barTaylorError_def]
    change (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) * ((Real.sqrt ω : ℂ) * ∫ s : ℝ, f_k s) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hfk_zero]
    have hpull : (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) * ∫ s in S_s, f_k s =
        ∫ s in S_s, term k s := by rw [← integral_const_mul]
    calc (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) * ((Real.sqrt ω : ℂ) * ∫ s in S_s, f_k s)
        = (Real.sqrt ω : ℂ) * ((Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) * ∫ s in S_s, f_k s) := by ring
      _ = (Real.sqrt ω : ℂ) * ∫ s in S_s, term k s := by rw [hpull]
  simp_rw [hbar_set, ← Finset.mul_sum]
  rw [taylorError_def, uSup_def, uTildeSup_def]
  change (Real.sqrt ω : ℂ) * (∫ s : ℝ, g_u s) - (Real.sqrt ω : ℂ) * (∫ s : ℝ, g_t s) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgu_zero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hgt_zero, ← mul_sub,
    ← integral_sub hgu_int hgt_int, ← integral_range_sum (q / 2 + 1) term hterm_int]
  congr 1
  refine setIntegral_congr_fun hSs_comp.measurableSet fun s _ ↦ ?_
  dsimp only [g_u, g_t, term]
  rw [AExact_def, ATilde_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Parity invariance of the overall Taylor order: $q^*(2k+1) = q^*(2k)$. -/
theorem qStar_two_mul_add_one (k : ℕ) : qStar (2 * k + 1) = qStar (2 * k) := by
  simp only [qStar_def]
  omega

private lemma qBar_add_two_mul_eq_qStar {q k : ℕ} (hk : 2 * k ≤ q) :
    qBar (q - 2 * k) + 2 * k = qStar q := by
  rw [qBar_def, qStar_eq_ite]
  have hev : Even (q - 2 * k) ↔ Even q := by
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m + k, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨m - k, by omega⟩
  by_cases hq : Even q
  · have hq' : Even (q - 2 * k) := hev.mpr hq
    simp [hq, hq']; omega
  · have hq' : ¬Even (q - 2 * k) := fun h ↦ hq (hev.mp h)
    simp [hq, hq']; omega

/-- Full asymptotic leading-order expansion of `taylorError`:
`‖taylorError - cStar * √ω * η^{qStar + 1}‖ ≤ C * √ω * η^{qStar + 2}`. -/
theorem th_e1_asymptotic {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ}
    {p q : ℕ} {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q) (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
        let η : ℝ := beamWidth ϕ m ω x
        ‖taylorError A ϕ X cutoff q ω x -
            cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)‖ ≤
          C * Real.sqrt ω * η ^ (qStar q + 2) := by
  intro m
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  have hm_inv : ∀ x : ℝ, X (m x) = x := e.apply_symm_apply
  have hsingle : ∀ k : Fin (q / 2 + 1),
      ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
        ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
          let η : ℝ := beamWidth ϕ m ω x
          ‖barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
              cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
                (η : ℂ) ^ (qBar (q - 2 * k.1) + 1)‖ ≤
            C * Real.sqrt ω * η ^ (qBar (q - 2 * k.1) + 2) := fun k ↦ by
    have hk : k.1 ≤ q / 2 := Nat.lt_succ_iff.mp k.2
    have h2k : 2 * k.1 ≤ q := by omega
    have hAk := hA1.2.1 k.1 hk
    have hsub : p + q + 2 - 2 * k.1 = p + (q - 2 * k.1) + 2 := by omega
    rw [hsub] at hAk
    have hpar : Even (q - (q - 2 * k.1)) := by
      rw [show q - (q - 2 * k.1) = 2 * k.1 by omega]; exact even_two_mul k.1
    exact barTaylorError_asymptotic (Nat.sub_le q (2 * k.1)) hpar hA1.1 hAk.1 hAk.2
      hA1.2.2.1 hA1.2.2.2.1 hA1.2.2.2.2 hA2 hA3 hA4 hCR hc2
  choose αk hαk_pos hαk using hsingle
  let α₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty αk
  have hα₀_pos : 0 < α₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hαk_pos k
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  have hk_bd : ∀ k : Fin (q / 2 + 1), ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
      let η : ℝ := beamWidth ϕ m ω x
      ‖barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
            (η : ℂ) ^ (qBar (q - 2 * k.1) + 1)‖ ≤
        C * Real.sqrt ω * η ^ (qBar (q - 2 * k.1) + 2) := fun k ↦
    hαk k α cutoff hα (hα_le.trans (Finset.inf'_le _ (Finset.mem_univ k))) hA5
  choose Ck hCk_pos hCk using hk_bd
  have hc1_pos : 0 < c₁φ :=
    hA4.1.trans_le ((hA4.imPhiXX_bounds hm_inv 0).1.trans (hA4.imPhiXX_bounds hm_inv 0).2)
  let C : ℝ := (∑ k : Fin (q / 2 + 1), c₁φ ^ k.1 * Ck k) + 1
  have hC_pos : 0 < C := by
    have hs : 0 ≤ ∑ k : Fin (q / 2 + 1), c₁φ ^ k.1 * Ck k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hc1_pos.le k.1) (hCk_pos k).le
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun ω x hω ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hη_sq_ω : ω⁻¹ = η ^ 2 * imPhiXX ϕ m x := by
    have h1 := mul_beamWidth_sq_mul_imPhiXX hω_pos him_pos
    exact (eq_inv_of_mul_eq_one_right (by linear_combination h1)).symm
  dsimp only [η]
  rw [taylorError_eq_sum_barTaylorError hA1 hA3 hA5 ω x, cStar_def]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ k : Fin (q / 2 + 1),
      (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
          barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
        (Complex.I * (ω : ℂ) * (η : ℂ) ^ 2) ^ (-(k.1 : ℤ)) *
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1) =
      (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
        (barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
            (η : ℂ) ^ (qBar (q - 2 * k.1) + 1)) := fun k ↦ by
    have hk : k.1 ≤ q / 2 := Nat.lt_succ_iff.mp k.2
    have hqeq := qBar_add_two_mul_eq_qStar (by omega : 2 * k.1 ≤ q)
    have h1 : (Complex.I * (ω : ℂ) * (η : ℂ) ^ 2) ^ (-(k.1 : ℤ)) * (η : ℂ) ^ (qStar q + 1) =
        (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) * (η : ℂ) ^ (qBar (q - 2 * k.1) + 1) := by
      rw [mul_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        show qStar q + 1 = 2 * k.1 + (qBar (q - 2 * k.1) + 1) by omega, pow_add, ← pow_mul]
      field_simp [hη_ne]
    calc (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
          barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
        (Complex.I * (ω : ℂ) * (η : ℂ) ^ 2) ^ (-(k.1 : ℤ)) *
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)
        = (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
            barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
            ((Complex.I * (ω : ℂ) * (η : ℂ) ^ 2) ^ (-(k.1 : ℤ)) * (η : ℂ) ^ (qStar q + 1)) := by
          ring
      _ = (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
            barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
            ((Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) * (η : ℂ) ^ (qBar (q - 2 * k.1) + 1)) := by
          rw [h1]
      _ = _ := by ring
  have hsum_bd : ‖∑ k : Fin (q / 2 + 1),
      (Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
        (barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
          cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
            (η : ℂ) ^ (qBar (q - 2 * k.1) + 1))‖ ≤
      C * Real.sqrt ω * η ^ (qStar q + 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ k : Fin (q / 2 + 1),
          ‖(Complex.I * (ω : ℂ)) ^ (-(k.1 : ℤ)) *
            (barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
               cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
                 (η : ℂ) ^ (qBar (q - 2 * k.1) + 1))‖ ≤
        ∑ k : Fin (q / 2 + 1), (c₁φ ^ k.1 * Ck k) * Real.sqrt ω * η ^ (qStar q + 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : k.1 ≤ q / 2 := Nat.lt_succ_iff.mp k.2
      have hqeq := qBar_add_two_mul_eq_qStar (by omega : 2 * k.1 ≤ q)
      rw [norm_mul, Complex.norm_zpow, zpow_neg, zpow_natCast, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos, ← inv_pow, hη_sq_ω, mul_pow,
        ← pow_mul]
      have hsub := hCk k ω x hω
      dsimp only at hsub
      calc (η ^ (2 * k.1) * imPhiXX ϕ m x ^ k.1) *
            ‖barTaylorError (A k.1) ϕ X cutoff q (q - 2 * k.1) ω x -
              cBar (A k.1) ϕ m q (q - 2 * k.1) ω x * (Real.sqrt ω : ℂ) *
                (η : ℂ) ^ (qBar (q - 2 * k.1) + 1)‖
          ≤ (η ^ (2 * k.1) * c₁φ ^ k.1) * (Ck k * Real.sqrt ω * η ^ (qBar (q - 2 * k.1) + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ him_pos.le him_bounds.2 _)
              (by positivity)) hsub (norm_nonneg _) (by positivity)
        _ = (c₁φ ^ k.1 * Ck k) * Real.sqrt ω *
              (η ^ (2 * k.1) * η ^ (qBar (q - 2 * k.1) + 2)) := by ring
        _ = (c₁φ ^ k.1 * Ck k) * Real.sqrt ω * η ^ (qStar q + 2) := by
            rw [← pow_add, show 2 * k.1 + (qBar (q - 2 * k.1) + 2) = qStar q + 2 by omega]
    refine hle.trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hC_le : ∑ k : Fin (q / 2 + 1), c₁φ ^ k.1 * Ck k ≤ C := by dsimp only [C]; linarith
    gcongr
  exact le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl fun k _ ↦ hterm k))) hsum_bd

/-- Main Taylor expansion error theorem (`th_e1`): under assumptions `(A1)`–`(A5)`,
`‖taylorError A ϕ X cutoff q ω x‖ ≤ C * ω ^ (-q* / 2)` uniformly in `x : ℝ` and `ω ≥ c₂`. -/
theorem th_e1 {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ}
    {p q : ℕ} {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q) (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
        ‖taylorError A ϕ X cutoff q ω x‖ ≤ C * ω ^ (-(qStar q : ℝ) / 2) := by
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  let m : ℝ → ℝ := e.symm
  have hm_inv : ∀ x : ℝ, X (m x) = x := e.apply_symm_apply
  obtain ⟨B, hB_pos, hB⟩ := norm_cStar_le hA1 hA2 hA3 hA4 hCR
  obtain ⟨α₀, hα₀_pos, hasy⟩ := th_e1_asymptotic hA1 hA2 hA3 hA4 hCR hc2
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let K_c0 : ℝ := c₀φ ^ (-((qStar q + 1 : ℕ) : ℝ) / 2)
  have hKc0_pos : 0 < K_c0 := Real.rpow_pos_of_pos hA4.1 _
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hasy α cutoff hα hα_le hA5
  let C : ℝ := (B + C₁ * η_max) * K_c0 + 1
  refine ⟨C, by positivity, fun ω x hω ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  have hη_rpow : η ≤ c₀φ ^ (-(1 / 2 : ℝ)) * ω ^ (-(1 / 2 : ℝ)) := by
    dsimp only [η]; rw [beamWidth_def]
    have h1 : (Real.sqrt (ω * imPhiXX ϕ m x))⁻¹ ≤ (Real.sqrt (ω * c₀φ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hω_pos hA4.1))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left him_bounds.1 hω_pos.le))
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul hω_pos.le, mul_inv, mul_comm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hA4.1.le, ← Real.rpow_neg hω_pos.le]
  have hsqrt_η_pow : Real.sqrt ω * η ^ (qStar q + 1) ≤ K_c0 * ω ^ (-(qStar q : ℝ) / 2) := by
    have h1 : η ^ (qStar q + 1) ≤ (c₀φ ^ (-(1 / 2 : ℝ)) * ω ^ (-(1 / 2 : ℝ))) ^ (qStar q + 1) :=
      pow_le_pow_left₀ hη_pos.le hη_rpow _
    have h2 : (c₀φ ^ (-(1 / 2 : ℝ)) * ω ^ (-(1 / 2 : ℝ))) ^ (qStar q + 1) =
        K_c0 * ω ^ (-((qStar q + 1 : ℕ) : ℝ) / 2) := by
      dsimp only [K_c0]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA4.1.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hω_pos.le]
      congr 2 <;> ring
    calc Real.sqrt ω * η ^ (qStar q + 1)
        ≤ Real.sqrt ω * (K_c0 * ω ^ (-((qStar q + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.sqrt_nonneg ω)
      _ = K_c0 * (ω ^ (1 / 2 : ℝ) * ω ^ (-((qStar q + 1 : ℕ) : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = K_c0 * ω ^ (-(qStar q : ℝ) / 2) := by
          rw [← Real.rpow_add hω_pos]; congr 2; push_cast; ring
  have hasy_bd := hC₁ ω x hω
  dsimp only at hasy_bd
  have hsplit : taylorError A ϕ X cutoff q ω x =
      (taylorError A ϕ X cutoff q ω x -
        cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)) +
      cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1) := by ring
  have hcS : ‖cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)‖ ≤
      B * (Real.sqrt ω * η ^ (qStar q + 1)) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω), abs_of_pos hη_pos]
    calc ‖cStar A ϕ m q ω x‖ * Real.sqrt ω * η ^ (qStar q + 1)
        = ‖cStar A ϕ m q ω x‖ * (Real.sqrt ω * η ^ (qStar q + 1)) := by ring
      _ ≤ B * (Real.sqrt ω * η ^ (qStar q + 1)) :=
          mul_le_mul_of_nonneg_right (hB ω hω_pos x) (by positivity)
  have herr_bd : C₁ * Real.sqrt ω * η ^ (qStar q + 2) ≤
      (C₁ * η_max) * (Real.sqrt ω * η ^ (qStar q + 1)) := by
    have : η ^ (qStar q + 2) = η * η ^ (qStar q + 1) := by rw [← pow_succ']
    rw [this]
    calc C₁ * Real.sqrt ω * (η * η ^ (qStar q + 1))
        ≤ C₁ * Real.sqrt ω * (η_max * η ^ (qStar q + 1)) := by gcongr
      _ = (C₁ * η_max) * (Real.sqrt ω * η ^ (qStar q + 1)) := by ring
  calc ‖taylorError A ϕ X cutoff q ω x‖
      ≤ ‖taylorError A ϕ X cutoff q ω x -
            cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)‖ +
          ‖cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
    _ ≤ C₁ * Real.sqrt ω * η ^ (qStar q + 2) + B * (Real.sqrt ω * η ^ (qStar q + 1)) :=
        add_le_add hasy_bd hcS
    _ ≤ (C₁ * η_max) * (Real.sqrt ω * η ^ (qStar q + 1)) +
          B * (Real.sqrt ω * η ^ (qStar q + 1)) := add_le_add herr_bd le_rfl
    _ = (B + C₁ * η_max) * (Real.sqrt ω * η ^ (qStar q + 1)) := by ring
    _ ≤ (B + C₁ * η_max) * (K_c0 * ω ^ (-(qStar q : ℝ) / 2)) := by gcongr
    _ = ((B + C₁ * η_max) * K_c0) * ω ^ (-(qStar q : ℝ) / 2) := by ring
    _ ≤ C * ω ^ (-(qStar q : ℝ) / 2) := by
        have hle : (B + C₁ * η_max) * K_c0 ≤ C := by dsimp only [C]; linarith
        gcongr

end FullTaylorError

end Papers.arxiv_0908_3416
