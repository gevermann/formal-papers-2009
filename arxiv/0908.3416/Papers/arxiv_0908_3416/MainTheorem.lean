module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0908_3416.ConstCoeff
public import Papers.arxiv_0908_3416.ConstCoeffModel
public import Papers.arxiv_0908_3416.DiscretizationError
public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorDefs
public import Papers.arxiv_0908_3416.TaylorError

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Gaussian Beam Superposition Error Theorem (`main_thm`)

Unifies the Taylor expansion error theorem (`th_e1`), its leading-order asymptotic expansion
(`th_e1_asymptotic`), and the discretization error theorem (`th_e2`) into Theorem 1
(`\label{main_thm}`) of Motamed and Runborg (2010), together with Remark 1 (first-order beams
`q = 0`), Remark 2 (`\label{taylremark}`, matching convergence rates of `(2k+1)`-st and `(2k+2)`-nd
order beams),
and non-vacuous intended-domain instantiations on both the general non-quadratic model
(`intendedDomain_witness`) and the constant-coefficient straight-line model
(`constLine_intendedDomain_witness`).

## Main declarations

* `Papers.«arxiv-0908.3416».main_thm`: unified Main Theorem (`\label{main_thm}`) bounding
  `‖uSup - uTildeDisc‖ ≤ ‖taylorError‖ + ‖discError‖`, `‖taylorError‖ ≤ C₁ * ω ^ (-q*/2)`,
  `‖discError‖ ≤ C₂ * (h / η)^p`, the leading asymptotic expansion around `cStar * √ω * η^{q*+1}`,
  and the combined bound `C₁ * ω ^ (-q*/2) + C₂ * (h / η)^p` under a shared cutoff threshold `α₀`.
* `Papers.«arxiv-0908.3416».main_thm_firstOrder`: Remark 1 specialization at `q = 0` (`q* = 2`,
  first-order convergence `O(ω⁻¹)` matching geometrical optics).
* `Papers.«arxiv-0908.3416».main_thm_even_odd_rate`: Remark 2 (`\label{taylremark}`) parity theorem
  showing `q = 2*k+1` attains the same `ω^{-(k+1)}` exponent as `q = 2*k`.
* `Papers.«arxiv-0908.3416».main_thm_intendedDomain_nonvacuous`: concrete joint non-vacuity of all
  hypotheses and conclusions of `main_thm` on nontrivial objects.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §3.2):
  * Theorem 1 (Eqs. (22)–(23)): `main_thm`.
  * Remark 1 (first-order beams): `main_thm_firstOrder`.
  * Remark 2 (even- vs. odd-order beams): `main_thm_even_odd_rate`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Real Complex

section MainTheoremSection

/-- **Main Theorem** (`\label{main_thm}`): For `(q + 1)`-th order Gaussian beams under standing
assumptions `(A1)`–`(A4)` and central-ray phase orthogonality, there is a cutoff radius threshold
`α₀ > 0` such that for any `(A5)` cutoff with `0 < α ≤ α₀`, there exist uniform constants
`C₁, C₂, C' > 0` (independent of `ω`, `h`, and `x`) satisfying:
1. `‖u_s(x) - ũ_s^D(x)‖ ≤ ‖E^T(x)‖ + ‖E^D(x)‖`,
2. `‖E^T(x)‖ ≤ C₁ * ω ^ (-q* / 2)` (`\label{OR:eq:th_e1}`),
3. `‖E^D(x)‖ ≤ C₂ * (h / η(x)) ^ p` (`\label{OR:eq:th_e2}`),
4. `‖E^T(x) - C*(x) √ω η(x)^{q* + 1}‖ ≤ C' √ω η(x)^{q* + 2}`,
5. `‖u_s(x) - ũ_s^D(x)‖ ≤ C₁ * ω ^ (-q* / 2) + C₂ * (h / η(x)) ^ p`. -/
theorem main_thm {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ}
    {p q : ℕ} {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q) (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C₁ > 0, ∃ C₂ > 0, ∃ C' > 0, ∀ ω h x : ℝ, c₂ ≤ ω → 0 < h →
        let η : ℝ := beamWidth ϕ m ω x
        ‖uSup A ϕ X cutoff q ω x - uTildeDisc A ϕ X cutoff q ω h x‖ ≤
            ‖taylorError A ϕ X cutoff q ω x‖ + ‖discError A ϕ X cutoff q ω h x‖ ∧
          ‖taylorError A ϕ X cutoff q ω x‖ ≤ C₁ * ω ^ (-(qStar q : ℝ) / 2) ∧
          ‖discError A ϕ X cutoff q ω h x‖ ≤ C₂ * (h / η) ^ p ∧
          ‖taylorError A ϕ X cutoff q ω x -
              cStar A ϕ m q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qStar q + 1)‖ ≤
            C' * Real.sqrt ω * η ^ (qStar q + 2) ∧
          ‖uSup A ϕ X cutoff q ω x - uTildeDisc A ϕ X cutoff q ω h x‖ ≤
            C₁ * ω ^ (-(qStar q : ℝ) / 2) + C₂ * (h / η) ^ p := by
  intro m
  obtain ⟨α₁, hα₁_pos, h1⟩ := th_e1 hA1 hA2 hA3 hA4 hCR hc2
  obtain ⟨α₂, hα₂_pos, h2⟩ := th_e2 hA1 hA2 hA3 hA4 hCR hc2
  obtain ⟨α₃, hα₃_pos, hasy⟩ := th_e1_asymptotic hA1 hA2 hA3 hA4 hCR hc2
  refine ⟨min α₁ (min α₂ α₃), lt_min hα₁_pos (lt_min hα₂_pos hα₃_pos),
    fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := h1 α cutoff hα (hα_le.trans (min_le_left _ _)) hA5
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    h2 α cutoff hα (hα_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hA5
  obtain ⟨C', hC'_pos, hC'⟩ :=
    hasy α cutoff hα (hα_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hA5
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos, fun ω h x hω hh ↦ ?_⟩
  have hsplit : uSup A ϕ X cutoff q ω x - uTildeDisc A ϕ X cutoff q ω h x =
      taylorError A ϕ X cutoff q ω x + discError A ϕ X cutoff q ω h x := by
    rw [taylorError_def, discError_def]; ring
  have htri : ‖uSup A ϕ X cutoff q ω x - uTildeDisc A ϕ X cutoff q ω h x‖ ≤
      ‖taylorError A ϕ X cutoff q ω x‖ + ‖discError A ϕ X cutoff q ω h x‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have he1 := hC₁ ω x hω
  have he2 := hC₂ ω h x hω hh
  have ha := hC' ω x hω
  exact ⟨htri, he1, he2, ha, htri.trans (add_le_add he1 he2)⟩

/-- **Remark 1 (First-order beams, `q = 0`)**: For `q = 0`, `qStar 0 = 2`, so the Taylor error
is first-order `O(ω⁻¹)` (matching geometrical optics), and when `h < η(x)` the discretization
factor satisfies `(h / η(x))^p < 1` and `(h / η(x))^p ≤ (h / η(x))^2`. -/
theorem main_thm_firstOrder {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ}
    {p : ℕ} {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p 0) (hA2 : AssumpA2 ϕ X p 0 pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    qStar 0 = 2 ∧
      ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
        ∃ C₁ > 0, ∃ C₂ > 0, ∀ ω h x : ℝ, c₂ ≤ ω → 0 < h →
          let η : ℝ := beamWidth ϕ m ω x
          ‖taylorError A ϕ X cutoff 0 ω x‖ ≤ C₁ * ω⁻¹ ∧
            ‖discError A ϕ X cutoff 0 ω h x‖ ≤ C₂ * (h / η) ^ p ∧
            ‖uSup A ϕ X cutoff 0 ω x - uTildeDisc A ϕ X cutoff 0 ω h x‖ ≤
              C₁ * ω⁻¹ + C₂ * (h / η) ^ p ∧
            (h < η → (h / η) ^ p < 1 ∧ (h / η) ^ p ≤ (h / η) ^ 2) := by
  intro m
  have hq0 : qStar 0 = 2 := by simp [qStar_def]
  refine ⟨hq0, ?_⟩
  obtain ⟨α₀, hα₀_pos, hmain⟩ := main_thm hA1 hA2 hA3 hA4 hCR hc2
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, _, _, hbd⟩ := hmain α cutoff hα hα_le hA5
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun ω h x hω hh ↦ ?_⟩
  obtain ⟨_, he1, he2, _, hcomb⟩ := hbd ω h x hω hh
  have hω_pos : 0 < ω := hc2.trans_le hω
  have hrpow : ω ^ (-(qStar 0 : ℝ) / 2) = ω⁻¹ := by
    rw [hq0]; norm_num; exact Real.rpow_neg_one ω
  rw [hrpow] at he1 hcomb
  refine ⟨he1, he2, hcomb, fun hh_lt ↦ ?_⟩
  have hη_pos : 0 < beamWidth ϕ m ω x := hh.trans hh_lt
  have hratio_pos : 0 < h / beamWidth ϕ m ω x := div_pos hh hη_pos
  have hratio_lt : h / beamWidth ϕ m ω x < 1 := (div_lt_one hη_pos).mpr hh_lt
  have hp2 : 2 ≤ p := hA1.1
  exact ⟨pow_lt_one₀ hratio_pos.le hratio_lt (by omega),
    pow_le_pow_of_le_one hratio_pos.le hratio_lt.le hp2⟩

/-- **Remark 2 (`\label{taylremark}`, even- vs. odd-order beams)**: For every `k : ℕ`,
`q = 2*k + 1` (even-order beam) and `q = 2*k` (odd-order beam) share the exact same Taylor
exponent `qStar (2*k + 1) = qStar (2*k) = 2 * (k + 1)`, so `main_thm` gives rate
`ω ^ (-(k + 1 : ℝ))` for `q = 2*k + 1` with no extra `1/2` power gained over `q = 2*k`. -/
theorem main_thm_even_odd_rate {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ}
    {p k : ℕ} {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hA1 : AssumpA1 A ϕ X p (2 * k + 1)) (hA2 : AssumpA2 ϕ X p (2 * k + 1) pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    qStar (2 * k + 1) = qStar (2 * k) ∧
      qStar (2 * k) = 2 * (k + 1) ∧
      ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
        ∃ C₁ > 0, ∀ ω x : ℝ, c₂ ≤ ω →
          ‖taylorError A ϕ X cutoff (2 * k + 1) ω x‖ ≤ C₁ * ω ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hpar := qStar_two_mul_add_one k
  have hval : qStar (2 * k) = 2 * (k + 1) := by simp [qStar_def]
  refine ⟨hpar, hval, ?_⟩
  obtain ⟨α₀, hα₀_pos, hmain⟩ := main_thm hA1 hA2 hA3 hA4 hCR hc2
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, _, _, _, _, hbd⟩ := hmain α cutoff hα hα_le hA5
  refine ⟨C₁, hC₁_pos, fun ω x hω ↦ ?_⟩
  have he1 := (hbd ω 1 x hω one_pos).2.1
  have hexp : -(qStar (2 * k + 1) : ℝ) / 2 = -((k + 1 : ℕ) : ℝ) := by
    rw [hpar, hval]; push_cast; ring
  rwa [hexp] at he1

/-- **Joint non-vacuous intended-domain instantiation** of `main_thm`: constructs concrete
nontrivial `(A, ϕ, X)` models (`intendedDomain_witness` and `constLine_intendedDomain_witness`)
together with explicit smooth cutoffs `smoothRadialCutoff α` satisfying every hypothesis and
conclusion of `main_thm` simultaneously. -/
theorem main_thm_intendedDomain_nonvacuous :
    (∃ (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (α : ℝ),
      0 < α ∧ AssumpA1 A ϕ X 2 0 ∧ AssumpA2 ϕ X 2 0 3 2187 ∧ AssumpA3 X 2 2 ∧
        AssumpA4 ϕ X 1 1 ∧ IsCentralRayPhase ϕ X ∧ AssumpA5 α (smoothRadialCutoff α) ∧
        (∀ x : ℝ, X (m x) = x) ∧ X 1 ≠ X 0 ∧ A 0 (1, 0) ≠ A 0 (0, 0) ∧
        0 < (ϕ (1, 0)).im ∧
        ∃ C₁ > 0, ∃ C₂ > 0, ∃ C' > 0, ∀ ω h x : ℝ, 1 ≤ ω → 0 < h →
          let η : ℝ := beamWidth ϕ m ω x
          ‖uSup A ϕ X (smoothRadialCutoff α) 0 ω x -
              uTildeDisc A ϕ X (smoothRadialCutoff α) 0 ω h x‖ ≤
            C₁ * ω⁻¹ + C₂ * (h / η) ^ 2 ∧
          ‖taylorError A ϕ X (smoothRadialCutoff α) 0 ω x -
              cStar A ϕ m 0 ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ 3‖ ≤
            C' * Real.sqrt ω * η ^ 4) ∧
      (∃ α : ℝ, 0 < α ∧ AssumpA5 α (smoothRadialCutoff α) ∧
        AssumpA1 (constLineAmp 1 1) (constLinePhase 1 1) id 2 0 ∧
        (∃ C > 0, AssumpA2 (constLinePhase 1 1) id 2 0 4 C) ∧
        AssumpA3 id 1 1 ∧ AssumpA4 (constLinePhase 1 1) id (1 / 2) (1 / 2) ∧
        IsCentralRayPhase (constLinePhase 1 1) id ∧
        (∀ ω x : ℝ, cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω x =
          Complex.exp (Complex.I * (ω : ℂ)) * ((3 * Real.sqrt Real.pi / 32 : ℝ) : ℂ)) ∧
        ∃ C₁ > 0, ∃ C₂ > 0, ∃ C' > 0, ∀ ω h x : ℝ, 1 ≤ ω → 0 < h →
          let η : ℝ := beamWidth (constLinePhase 1 1) id ω x
          ‖uSup (constLineAmp 1 1) (constLinePhase 1 1) id (smoothRadialCutoff α) 0 ω x -
              uTildeDisc (constLineAmp 1 1) (constLinePhase 1 1) id
                (smoothRadialCutoff α) 0 ω h x‖ ≤
            C₁ * ω⁻¹ + C₂ * (h / η) ^ 2 ∧
          ‖taylorError (constLineAmp 1 1) (constLinePhase 1 1) id
              (smoothRadialCutoff α) 0 ω x -
              cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω x *
                (Real.sqrt ω : ℂ) * (η : ℂ) ^ 3‖ ≤
            C' * Real.sqrt ω * η ^ 4) := by
  constructor
  · obtain ⟨A, ϕ, X, _, hA1, hA2, hA3, hA4, hCR, _, hXne, hAne, hϕim, _⟩ :=
      intendedDomain_witness
    obtain ⟨α₀, hα₀_pos, hmain⟩ := main_thm hA1 hA2 hA3 hA4 hCR one_pos
    let α : ℝ := min α₀ 1
    have hα_pos : 0 < α := lt_min hα₀_pos one_pos
    have hA5 := assumpA5_smoothRadialCutoff hα_pos
    obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos, hbd⟩ :=
      hmain α (smoothRadialCutoff α) hα_pos (min_le_left _ _) hA5
    let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
    refine ⟨A, ϕ, X, e.symm, α, hα_pos, hA1, hA2, hA3, hA4, hCR, hA5, e.apply_symm_apply,
      hXne, hAne, hϕim, C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos, fun ω h x hω hh ↦ ?_⟩
    obtain ⟨_, _, _, ha, hcomb⟩ := hbd ω h x hω hh
    have hq0 : qStar 0 = 2 := by simp [qStar_def]
    have hω_pos : 0 < ω := lt_of_lt_of_le one_pos hω
    have hrpow : ω ^ (-(qStar 0 : ℝ) / 2) = ω⁻¹ := by
      rw [hq0]; norm_num; exact Real.rpow_neg_one ω
    rw [hrpow] at hcomb
    rw [hq0] at ha
    exact ⟨hcomb, ha⟩
  · have hw := constLine_intendedDomain_witness (Q₀ := 1) (yStar := 1) (α := 1) one_pos one_pos
    obtain ⟨C_A2, hCA2_pos, hA2⟩ := hw.2.1
    have hA4 : AssumpA4 (constLinePhase 1 1) id (1 / 2) (1 / 2) := by
      convert hw.2.2.2.1 using 2 <;> norm_num
    obtain ⟨α₀, hα₀_pos, hmain⟩ := main_thm hw.1 hA2 hw.2.2.1 hA4 hw.2.2.2.2.1 one_pos
    let α : ℝ := min α₀ 1
    have hα_pos : 0 < α := lt_min hα₀_pos one_pos
    have hA5 := assumpA5_smoothRadialCutoff hα_pos
    obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos, hbd⟩ :=
      hmain α (smoothRadialCutoff α) hα_pos (min_le_left _ _) hA5
    let e := contDiffDiffeomorph_of_deriv_bounds hw.2.2.1.1 hw.1.2.2.2.1 hw.2.2.1.2
    have hm_eq : (e.symm : ℝ → ℝ) = id := funext fun x ↦ by
      change (e.symm x) = x
      calc e.symm x = id (e.symm x) := rfl
        _ = e (e.symm x) := by rw [coe_contDiffDiffeomorph_of_deriv_bounds]
        _ = x := e.apply_symm_apply x
    have hcStar_x (ω x : ℝ) : cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω x =
        Complex.exp (Complex.I * (ω : ℂ)) * ((3 * Real.sqrt Real.pi / 32 : ℝ) : ℂ) := by
      rw [constLine_cStar one_pos 1 ω x, ← constLine_cStar one_pos 1 ω 0,
        constLine_cStar_one_one]
    refine ⟨α, hα_pos, hA5, hw.1, ⟨C_A2, hCA2_pos, hA2⟩, hw.2.2.1, hA4, hw.2.2.2.2.1,
      hcStar_x, C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos,
      fun ω h x hω hh ↦ ?_⟩
    have hline := hbd ω h x hω hh
    dsimp only at hline
    rw [hm_eq] at hline
    obtain ⟨_, _, _, ha, hcomb⟩ := hline
    have hq0 : qStar 0 = 2 := by simp [qStar_def]
    have hω_pos : 0 < ω := lt_of_lt_of_le one_pos hω
    have hrpow : ω ^ (-(qStar 0 : ℝ) / 2) = ω⁻¹ := by
      rw [hq0]; norm_num; exact Real.rpow_neg_one ω
    rw [hrpow] at hcomb
    rw [hq0] at ha
    exact ⟨hcomb, ha⟩

end MainTheoremSection

end Papers.arxiv_0908_3416
