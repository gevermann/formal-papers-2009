module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.InitialBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_0905_2893.EntropyInequality
import Papers.arxiv_0905_2893.GronwallBootstrap

/-!
# Lemma 3.1, Counterexamples, and Main Quasineutral Limit Theorem (Theorem 1.1)

This module closes Section 3 and the main theorem of `arXiv:0905.2893v1`, using
`entropy_production_inequality` and `entropyProduction_bootstrap_single` to establish repaired
PDE-level Grönwall bounds (`lemma_3_1_gronwall` and `lemma_3_1_gronwall_quadratic`), compiling
disproofs of the two statement discrepancies in Lemma 3.1, and the main uniform
quasineutral convergence theorem (Theorem 1.1, eqs. (1.14)–(1.15)) together with
an explicit non-constant 3D torus witness.

## Main declarations

* `Papers.arxiv_0905_2893.lemma_3_1_gronwall` (Lemma 3.1, eqs. (3.10)–(3.11)):
  repaired PDE-level `O(λ^{2 - σ})` Grönwall bound for fixed `σ ∈ (0, 2)` with explicit `Γ^λ(0)`
  initial bound.
* `Papers.arxiv_0905_2893.lemma_3_1_gronwall_quadratic`:
  uniform `O(λ²)` PDE-level Grönwall bound with `T`-dependent constant `C > 0`.
* `Papers.arxiv_0905_2893.errata_lemma_3_1_missing_init_lyapunov_counterexample`:
  compiling disproof showing eqs. (3.8) and (3.10) alone allow a large constant root.
* `Papers.arxiv_0905_2893.errata_lemma_3_1_quantifier_order_counterexample`:
  compiling disproof showing eq. (3.11) cannot hold for all `σ ∈ (0, 2)` simultaneously with
  `λ₀` independent of `σ` and the same initial constant `\bar K`.
* `Papers.arxiv_0905_2893.theorem_1_1_quasineutral_limit`
  (Theorem 1.1, eqs. (1.14)–(1.15)):
  main uniform-in-time quasineutral limit convergence theorem for well-prepared initial data.
* `Papers.arxiv_0905_2893.theorem_1_1_quasineutral_limit_family`:
  family specialization on `[0, min T₀ T_*)` matching Theorem 1.1.
* `Papers.arxiv_0905_2893.theorem_1_1_quasineutral_limit_witness`:
  joint non-vacuity check instantiating `theorem_1_1_quasineutral_limit` on a smooth non-constant
  3D torus solution family.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Lemma 3.1, eqs. (3.10)–(3.11):
    `Papers.arxiv_0905_2893.lemma_3_1_gronwall`,
    `Papers.arxiv_0905_2893.lemma_3_1_gronwall_quadratic`
  * Theorem 1.1, eqs. (1.14)–(1.15):
    `Papers.arxiv_0905_2893.theorem_1_1_quasineutral_limit`,
    `Papers.arxiv_0905_2893.theorem_1_1_quasineutral_limit_family`

## Formalization notes

In `main.tex` (`arXiv:0905.2893v1`), Lemma 3.1 (lines 1508–1520)
has two statement discrepancies:
1. Eq. (3.10) only assumes `\bar{Γ}^λ(0) ≤ \bar K λ²`, omitting an `O(λ²)` bound on
   `Γ^λ(0)`; eqs. (3.8) and (3.10) alone admit the constant root `Γ(λ, t) = 2`.
2. Even with `Γ(λ, 0) ≤ C₀ λ²`, the quantifier `∀ σ ∈ (0, 2)` cannot sit inside `∃ λ₀ > 0`
   with the same constant `\bar K` on eq. (3.11) (`Γ(λ, t) = λ² e^t` violates `e λ² ≤ λ^{2-σ}`
   as `σ → 0^+`).
Both discrepancies are proved false via `errata_lemma_3_1_missing_init_lyapunov_counterexample` and
`errata_lemma_3_1_quantifier_order_counterexample`; Theorem 1.1 itself holds verbatim with `λ₀`
independent of `σ` by bootstrapping `Γ^λ(t) ≤ C λ²` first (`entropyProduction_bootstrap_single`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. PDE-Level Lemma 3.1 (Repaired) and Compiling Counterexamples -/

section Lemma31AndErrata

/-- Repaired PDE-level Lemma 3.1 (eqs. (3.10)–(3.11) of
`arXiv:0905.2893v1`) for a fixed `σ ∈ (0, 2)` and with the missing `O(λ²)` initial-Lyapunov
bound `Γ^λ(0) ≤ C₀ λ²` supplied alongside `\bar{Γ}^λ(0) ≤ \bar K λ²`: gives
`Γ^λ(t) ≤ \bar K λ^{2 - σ}` for all `λ ∈ (0, λ₀)` and `t ∈ [0, T]`. -/
theorem lemma_3_1_gronwall
    {μ κ₀ C₀ Kbar T lam₁ σ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ : WithTop ℝ} {TStar : ℝ → WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {nLam pLam ΦLam pressLam : ℝ → ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam : ℝ → ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hKbar : 0 < Kbar) (hT : 0 < T) (hT_lim : (T : WithTop ℝ) < T₀)
    (hlam₁ : 0 < lam₁) (hσ : σ ∈ Set.Ioo (0 : ℝ) 2)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀)
    (hFam : ∀ lam ∈ Set.Ioo 0 lam₁,
      IsElectroDiffusionSolution lam μ D (TStar lam)
        (nLam lam) (pLam lam) (ΦLam lam) (pressLam lam) (ELam lam) (vLam lam) ∧
      (T : WithTop ℝ) < TStar lam)
    (hinit : ∀ lam ∈ Set.Ioo 0 lam₁,
      lyapunovFunctional lam (errTotalDensity (nLam lam) (pLam lam) n p)
          (errVec (ELam lam) E) (errVec (vLam lam) v) 0 ≤ C₀ * lam ^ 2 ∧
        initReducedFunctional lam (errTotalDensity (nLam lam) (pLam lam) n p)
          (errVec (ELam lam) E) (errVec (vLam lam) v) ≤ Kbar * lam ^ 2) :
    ∃ lam₀ > 0, lam₀ ≤ lam₁ ∧
      ∀ lam ∈ Set.Ioo 0 lam₀, ∀ t ∈ Set.Icc 0 T,
        lyapunovFunctional lam (errTotalDensity (nLam lam) (pLam lam) n p)
          (errVec (ELam lam) E) (errVec (vLam lam) v) t ≤ Kbar * lam ^ (2 - σ) := by
  obtain ⟨c₀, hc₀, K, hK, lam₂, hlam₂, _, hineq⟩ :=
    entropy_production_inequality hLim hκ₀ hκ₀_pos hT.le hT_lim
  let lam₃ : ℝ := min lam₁ lam₂
  have hlam₃ : 0 < lam₃ := lt_min hlam₁ hlam₂
  have hsub : Set.Ioo (0 : ℝ) lam₃ ⊆ Set.Ioo 0 lam₁ := Set.Ioo_subset_Ioo_right (min_le_left _ _)
  obtain ⟨lam₀, hlam₀_pos, hlam₀_le, hbound⟩ :=
    entropyProduction_gronwall_sigma (c₀ := c₀) (K := K) (C₀ := C₀) (Kbar := Kbar)
      (T := T) (lam₁ := lam₃) (σ := σ)
      (Gamma := fun lam ↦ lyapunovFunctional lam
        (errTotalDensity (nLam lam) (pLam lam) n p) (errVec (ELam lam) E) (errVec (vLam lam) v))
      (G := fun lam ↦ dissipationFunctional lam
        (errTotalDensity (nLam lam) (pLam lam) n p) (errVec (ELam lam) E) (errVec (vLam lam) v))
      (GammaBar0 := fun lam ↦ initReducedFunctional lam
        (errTotalDensity (nLam lam) (pLam lam) n p) (errVec (ELam lam) E) (errVec (vLam lam) v))
      hc₀ hK hKbar hT hlam₃ hσ
      (fun lam hlam ↦ by
        obtain ⟨hSol, hTStar⟩ := hFam lam (hsub hlam)
        exact continuousOn_lyapunovFunctional hT.le (lt_min hT_lim hTStar) lam
          (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
            hLim.smooth_n hLim.smooth_p)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v))
      (fun lam hlam ↦ by
        obtain ⟨hSol, hTStar⟩ := hFam lam (hsub hlam)
        exact continuousOn_dissipationFunctional hT.le (lt_min hT_lim hTStar) lam
          (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
            hLim.smooth_n hLim.smooth_p)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v))
      (fun lam _ t _ ↦
        ⟨lyapunovFunctional_nonneg _ _ _ _ _, dissipationFunctional_nonneg _ _ _ _ _⟩)
      (fun lam hlam ↦ hinit lam (hsub hlam))
      (fun lam hlam t ht ↦ by
        obtain ⟨hSol, hTStar⟩ := hFam lam (hsub hlam)
        exact hineq hlam.1 (hlam.2.le.trans (min_le_right _ _)) hSol hTStar t ht)
  exact ⟨lam₀, hlam₀_pos, hlam₀_le.trans (min_le_left _ _), hbound⟩

/-- Uniform `O(λ²)` PDE-level Grönwall bound (Lemma 3.1 quadratic upgrade) yielding `C > 0`
and `0 < lam₀ ≤ lam₁` such that `Γ^λ(t) ≤ C λ²` for all `λ ∈ (0, λ₀)` and `t ∈ [0, T]`. -/
theorem lemma_3_1_gronwall_quadratic
    {μ κ₀ C₀ Kbar T lam₁ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ : WithTop ℝ} {TStar : ℝ → WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {nLam pLam ΦLam pressLam : ℝ → ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam : ℝ → ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hKbar : 0 < Kbar) (hT : 0 < T) (hT_lim : (T : WithTop ℝ) < T₀)
    (hlam₁ : 0 < lam₁)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀)
    (hFam : ∀ lam ∈ Set.Ioo 0 lam₁,
      IsElectroDiffusionSolution lam μ D (TStar lam)
        (nLam lam) (pLam lam) (ΦLam lam) (pressLam lam) (ELam lam) (vLam lam) ∧
      (T : WithTop ℝ) < TStar lam)
    (hinit : ∀ lam ∈ Set.Ioo 0 lam₁,
      lyapunovFunctional lam (errTotalDensity (nLam lam) (pLam lam) n p)
          (errVec (ELam lam) E) (errVec (vLam lam) v) 0 ≤ C₀ * lam ^ 2 ∧
        initReducedFunctional lam (errTotalDensity (nLam lam) (pLam lam) n p)
          (errVec (ELam lam) E) (errVec (vLam lam) v) ≤ Kbar * lam ^ 2) :
    ∃ C > 0, ∃ lam₀ > 0, lam₀ ≤ lam₁ ∧
      ∀ lam ∈ Set.Ioo 0 lam₀, ∀ t ∈ Set.Icc 0 T,
        lyapunovFunctional lam (errTotalDensity (nLam lam) (pLam lam) n p)
          (errVec (ELam lam) E) (errVec (vLam lam) v) t ≤ C * lam ^ 2 := by
  obtain ⟨c₀, hc₀, K, hK, lam₂, hlam₂, _, hineq⟩ :=
    entropy_production_inequality hLim hκ₀ hκ₀_pos hT.le hT_lim
  let lam₃ : ℝ := min lam₁ lam₂
  have hlam₃ : 0 < lam₃ := lt_min hlam₁ hlam₂
  have hsub : Set.Ioo (0 : ℝ) lam₃ ⊆ Set.Ioo 0 lam₁ := Set.Ioo_subset_Ioo_right (min_le_left _ _)
  obtain ⟨C, hC_pos, lam₀, hlam₀_pos, hlam₀_le, hbound⟩ :=
    entropyProduction_gronwall_quadratic (c₀ := c₀) (K := K) (C₀ := C₀) (Kbar := Kbar)
      (T := T) (lam₁ := lam₃)
      (Gamma := fun lam ↦ lyapunovFunctional lam
        (errTotalDensity (nLam lam) (pLam lam) n p) (errVec (ELam lam) E) (errVec (vLam lam) v))
      (G := fun lam ↦ dissipationFunctional lam
        (errTotalDensity (nLam lam) (pLam lam) n p) (errVec (ELam lam) E) (errVec (vLam lam) v))
      (GammaBar0 := fun lam ↦ initReducedFunctional lam
        (errTotalDensity (nLam lam) (pLam lam) n p) (errVec (ELam lam) E) (errVec (vLam lam) v))
      hc₀ hK hKbar hT hlam₃
      (fun lam hlam ↦ by
        obtain ⟨hSol, hTStar⟩ := hFam lam (hsub hlam)
        exact continuousOn_lyapunovFunctional hT.le (lt_min hT_lim hTStar) lam
          (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
            hLim.smooth_n hLim.smooth_p)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v))
      (fun lam hlam ↦ by
        obtain ⟨hSol, hTStar⟩ := hFam lam (hsub hlam)
        exact continuousOn_dissipationFunctional hT.le (lt_min hT_lim hTStar) lam
          (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
            hLim.smooth_n hLim.smooth_p)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E)
          (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v))
      (fun lam _ t _ ↦
        ⟨lyapunovFunctional_nonneg _ _ _ _ _, dissipationFunctional_nonneg _ _ _ _ _⟩)
      (fun lam hlam ↦ hinit lam (hsub hlam))
      (fun lam hlam t ht ↦ by
        obtain ⟨hSol, hTStar⟩ := hFam lam (hsub hlam)
        exact hineq hlam.1 (hlam.2.le.trans (min_le_right _ _)) hSol hTStar t ht)
  exact ⟨C, hC_pos, lam₀, hlam₀_pos, hlam₀_le.trans (min_le_left _ _), hbound⟩

/-- Disproof of Lemma 3.1 (`main.tex:1508–1520` of `arXiv:0905.2893v1`) without an initial bound
on `Γ(λ, 0)`: the constant family `Γ(λ, t) = 2`, `G(λ, t) = 0`, `GammaBar0(λ) = 0` satisfies
continuity, nonnegativity, eq. (3.8), and eq. (3.10) (`0 ≤ λ²`), yet violates eq. (3.11) for
every `λ₀ > 0` at `σ = 1` and `t = 0`. -/
theorem errata_lemma_3_1_missing_init_lyapunov_counterexample :
    ∃ (c₀ K Kbar T lam₁ : ℝ) (Gamma G : ℝ → ℝ → ℝ) (GammaBar0 : ℝ → ℝ),
      0 < c₀ ∧ 0 < K ∧ 0 < Kbar ∧ 0 < T ∧ 0 < lam₁ ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, ContinuousOn (Gamma lam) (Set.Icc 0 T) ∧
        ContinuousOn (G lam) (Set.Icc 0 T)) ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, ∀ t ∈ Set.Icc 0 T, 0 ≤ Gamma lam t ∧ 0 ≤ G lam t) ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, GammaBar0 lam ≤ Kbar * lam ^ 2) ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, ∀ t ∈ Set.Icc 0 T,
        Gamma lam t + c₀ * (∫ s in (0 : ℝ)..t, G lam s) ≤
          K * GammaBar0 lam + K * (Gamma lam t) ^ 2 + K * lam ^ 4 +
            K * (∫ s in (0 : ℝ)..t, Gamma lam s * G lam s) +
            K * (∫ s in (0 : ℝ)..t, (Gamma lam s + (Gamma lam s) ^ 2))) ∧
      ¬ (∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 (min lam₀ lam₁), ∀ σ ∈ Set.Ioo (0 : ℝ) 2,
          ∀ t ∈ Set.Icc 0 T, Gamma lam t ≤ Kbar * lam ^ (2 - σ)) := by
  refine ⟨1, 1, 1, 1, 1, (fun _ _ ↦ 2), (fun _ _ ↦ 0), (fun _ ↦ 0),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact ⟨continuousOn_const, continuousOn_const⟩
  · intro _ _ _ _; exact ⟨by norm_num, le_rfl⟩
  · intro lam _; positivity
  · intro lam _ t ht
    have h4 : (0 : ℝ) ≤ lam ^ 4 := by positivity
    have hint : (∫ _s in (0 : ℝ)..t, ((2 : ℝ) + 2 ^ 2)) = 6 * t := by
      rw [intervalIntegral.integral_const]; simp; ring
    simp only [mul_zero, one_mul, hint]
    linarith [ht.1]
  · rintro ⟨lam₀, hlam₀, hbad⟩
    let lam : ℝ := min (lam₀ / 2) (1 / 2)
    have hlam_pos : 0 < lam := lt_min (by positivity) (by norm_num)
    have hlam_lt : lam < min lam₀ 1 :=
      lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by norm_num))
    have hle := hbad lam ⟨hlam_pos, hlam_lt⟩ 1 ⟨zero_lt_one, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hle
    have hlam_half : lam ≤ 1 / 2 := min_le_right _ _
    linarith

/-- Disproof of the quantifier order and fixed constant `\bar K` in Lemma 3.1 (`main.tex:1508–1520`
of `arXiv:0905.2893v1`) even after adding `Γ(λ, 0) ≤ C₀ λ²`: the smooth family
`Γ(λ, t) = λ² e^t`, `G(λ, t) = 0`, `GammaBar0(λ) = λ²` satisfies eq. (3.8), eq. (3.10), and
`Γ(λ, 0) ≤ λ²` (`C₀ = \bar K = 1`), yet at `t = 1` violates
`Γ(λ, t) ≤ \bar K λ^{2 - σ}` for small `σ ∈ (0, 2)` whatever `λ₀ > 0` is chosen. -/
theorem errata_lemma_3_1_quantifier_order_counterexample :
    ∃ (c₀ K C₀ Kbar T lam₁ : ℝ) (Gamma G : ℝ → ℝ → ℝ) (GammaBar0 : ℝ → ℝ),
      0 < c₀ ∧ 0 < K ∧ 0 < Kbar ∧ 0 < T ∧ 0 < lam₁ ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, ContinuousOn (Gamma lam) (Set.Icc 0 T) ∧
        ContinuousOn (G lam) (Set.Icc 0 T)) ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, ∀ t ∈ Set.Icc 0 T, 0 ≤ Gamma lam t ∧ 0 ≤ G lam t) ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, Gamma lam 0 ≤ C₀ * lam ^ 2 ∧ GammaBar0 lam ≤ Kbar * lam ^ 2) ∧
      (∀ lam ∈ Set.Ioo 0 lam₁, ∀ t ∈ Set.Icc 0 T,
        Gamma lam t + c₀ * (∫ s in (0 : ℝ)..t, G lam s) ≤
          K * GammaBar0 lam + K * (Gamma lam t) ^ 2 + K * lam ^ 4 +
            K * (∫ s in (0 : ℝ)..t, Gamma lam s * G lam s) +
            K * (∫ s in (0 : ℝ)..t, (Gamma lam s + (Gamma lam s) ^ 2))) ∧
      ¬ (∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 (min lam₀ lam₁), ∀ σ ∈ Set.Ioo (0 : ℝ) 2,
          ∀ t ∈ Set.Icc 0 T, Gamma lam t ≤ Kbar * lam ^ (2 - σ)) := by
  refine ⟨1, 1, 1, 1, 1, (1 / 2), (fun lam t ↦ lam ^ 2 * Real.exp t), (fun _ _ ↦ 0),
    (fun lam ↦ lam ^ 2), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro lam _
    exact ⟨continuousOn_const.mul Real.continuous_exp.continuousOn, continuousOn_const⟩
  · intro lam _ t _; exact ⟨mul_nonneg (sq_nonneg _) (Real.exp_nonneg _), le_rfl⟩
  · intro lam _; simp
  · intro lam _ t ht
    have hint_exp : (∫ s in (0 : ℝ)..t, Real.exp s) = Real.exp t - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ Real.hasDerivAt_exp s) (Real.continuous_exp.intervalIntegrable 0 t),
        Real.exp_zero]
    have hint1 : (∫ s in (0 : ℝ)..t, lam ^ 2 * Real.exp s) = lam ^ 2 * (Real.exp t - 1) := by
      rw [intervalIntegral.integral_const_mul, hint_exp]
    have hint2 : (∫ s in (0 : ℝ)..t, (lam ^ 2 * Real.exp s + (lam ^ 2 * Real.exp s) ^ 2)) =
        (∫ s in (0 : ℝ)..t, lam ^ 2 * Real.exp s) +
          ∫ s in (0 : ℝ)..t, (lam ^ 2 * Real.exp s) ^ 2 := by
      refine intervalIntegral.integral_add ?_ ?_
      · exact (continuous_const.mul Real.continuous_exp).intervalIntegrable _ _
      · exact ((continuous_const.mul Real.continuous_exp).pow 2).intervalIntegrable _ _
    have hnn1 : 0 ≤ (lam ^ 2 * Real.exp t) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ lam ^ 4 := by positivity
    have hnn3 : 0 ≤ ∫ s in (0 : ℝ)..t, (lam ^ 2 * Real.exp s) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    simp only [mul_zero, one_mul, hint2, hint1]
    linarith [hnn1, hnn2, hnn3]
  · rintro ⟨lam₀, hlam₀, hbad⟩
    let lam : ℝ := min (lam₀ / 2) (1 / 4)
    have hlam_pos : 0 < lam := lt_min (by positivity) (by norm_num)
    have hlam_lt : lam < min lam₀ (1 / 2) :=
      lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by norm_num))
    have hlam_le_quarter : lam ≤ 1 / 4 := min_le_right _ _
    have hinv_gt1 : 1 < lam⁻¹ := by
      rw [one_lt_inv₀ hlam_pos]; linarith
    have hlog_pos : 0 < Real.log (lam⁻¹) := Real.log_pos hinv_gt1
    let σ : ℝ := min 1 (1 / (2 * Real.log (lam⁻¹)))
    have hσ_pos : 0 < σ := lt_min zero_lt_one (by positivity)
    have hσ_lt2 : σ < 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hle := hbad lam ⟨hlam_pos, hlam_lt⟩ σ ⟨hσ_pos, hσ_lt2⟩ 1 ⟨zero_le_one, le_rfl⟩
    have hrhs_eq : (1 : ℝ) * lam ^ (2 - σ) = lam ^ 2 * (lam⁻¹) ^ σ := by
      rw [one_mul, sub_eq_add_neg, Real.rpow_add hlam_pos, Real.rpow_neg hlam_pos.le,
        Real.inv_rpow hlam_pos.le, ← Real.rpow_natCast, Nat.cast_ofNat]
    have hpow_le : (lam⁻¹) ^ σ ≤ Real.exp (1 / 2) := by
      have h1 : Real.log (lam⁻¹) * σ ≤ 1 / 2 := by
        have h2 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (1 / (2 * Real.log (lam⁻¹))))
          hlog_pos.le
        have hlog_ne : Real.log (lam⁻¹) ≠ 0 := hlog_pos.ne'
        have hhalf : Real.log (lam⁻¹) * (1 / (2 * Real.log (lam⁻¹))) = 1 / 2 := by
          rw [show (1 / (2 * Real.log (lam⁻¹))) = (Real.log (lam⁻¹))⁻¹ * (1 / 2) by ring,
            ← mul_assoc, mul_inv_cancel₀ hlog_ne, one_mul]
        rwa [hhalf] at h2
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hinv_gt1)]
      exact Real.exp_le_exp.mpr h1
    have hexp_lt : Real.exp (1 / 2 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    have hlt_exp : (lam⁻¹) ^ σ < Real.exp 1 := hpow_le.trans_lt hexp_lt
    have hfull_lt : lam ^ 2 * (lam⁻¹) ^ σ < lam ^ 2 * Real.exp 1 :=
      mul_lt_mul_of_pos_left hlt_exp (sq_pos_of_pos hlam_pos)
    rw [hrhs_eq] at hle
    linarith

end Lemma31AndErrata

/-! ### 2. Main Quasineutral Limit Convergence Theorem (Theorem 1.1, eqs. (1.14)–(1.15)) -/

section MainTheorem

private lemma exists_electric_div_bound {T₀ : WithTop ℝ}
    {E : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hE_sm : IsSmoothVecOnTimeTorus T₀ E) {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ ME : ℝ, 0 ≤ ME ∧
      ∀ t ∈ Set.Icc 0 T,
        torusH1Sq (torusDiv (E t)) + torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ ME := by
  obtain ⟨M1, _, h1⟩ := exists_uniform_bound_on_Icc hT0 hT_lim hE_sm.torusDiv
  obtain ⟨M2, _, h2⟩ := exists_uniform_vec_bound_on_Icc hT0 hT_lim hE_sm.torusDiv.torusGrad
  obtain ⟨M3, _, h3⟩ := exists_uniform_bound_on_Icc hT0 hT_lim hE_sm.vecTimeDeriv.torusDiv
  refine ⟨M1 ^ 2 + 3 * M2 ^ 2 + M3 ^ 2, by positivity, fun t ht ↦ ?_⟩
  have ht0 : t ∈ timeInterval T₀ := Icc_subset_timeInterval hT_lim ht
  have hE_t := hE_sm.at_time ht0
  have hEt_t := hE_sm.vecTimeDeriv.at_time ht0
  have h1_eq : torusL2Sq (fun _ ↦ 1) = 1 := by simp [torusL2Sq_def]
  have hdivE_bd : torusL2Sq (torusDiv (E t)) ≤ M1 ^ 2 := by
    have h := torusL2Sq_mul_le_sup_mul hE_t.torusDiv (isSmoothTorus_const 1) (h1 t ht)
    simpa only [mul_one, h1_eq] using h
  have hgrad_bd : torusVecL2Sq (torusGrad (torusDiv (E t))) ≤ 3 * M2 ^ 2 := by
    rw [torusVecL2Sq_def]
    calc ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad (torusDiv (E t)) x j)
        ≤ ∑ _j : Fin 3, M2 ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have h := torusL2Sq_mul_le_sup_mul
            ((isSmoothTorusVec_iff _).1 hE_t.torusDiv.torusGrad j) (isSmoothTorus_const 1)
            (fun x ↦ h2 t ht x j)
          simpa only [mul_one, h1_eq] using h
      _ = 3 * M2 ^ 2 := by simp
  have hdivEt_bd : torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ M3 ^ 2 := by
    have h := torusL2Sq_mul_le_sup_mul hEt_t.torusDiv (isSmoothTorus_const 1) (h3 t ht)
    simpa only [mul_one, h1_eq] using h
  rw [torusH1Sq_def]
  linarith

/-- **Main Theorem (Quasineutral Limit of the 3D Electro-Diffusion Model, Theorem 1.1, eqs.
(1.14)–(1.15) of `arXiv:0905.2893v1`)**:
Let `(n, p, Φ, press, E, v)` be a smooth quasineutral limit solution on `[0, T₀) × 𝕋³`
satisfying the uniform strict positivity condition `n + p ≥ κ₀ > 0`. Then for every `T ∈ (0, T₀)`,
there exist `λ`-independent and `σ`-independent positive constants `K > 0` and `0 < lam₀ ≤ 1`
such that every smooth electro-diffusion solution `(n^λ, p^λ, Φ^λ, press^λ, E^λ, v^λ)` on
`[0, TStar) × 𝕋³` with `(T : WithTop ℝ) < TStar`, Debye length `lam ∈ (0, lam₀)`, and
well-prepared initial data (1.14) satisfies
`quasineutralErrorNorm lam nLam pLam n p ELam vLam E v t ≤ K * lam ^ (1 - σ / 2)`
for every `σ ∈ (0, 2)` and every `t ∈ [0, T]`. -/
theorem theorem_1_1_quasineutral_limit
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT_pos : 0 < T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∃ lam₀ > 0, lam₀ ≤ 1 ∧
      ∀ {lam : ℝ}, lam ∈ Set.Ioo 0 lam₀ →
        ∀ {TStar : WithTop ℝ}
          {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
          {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
          IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
          IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0) →
          (T : WithTop ℝ) < TStar →
          ∀ σ ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc 0 T,
            quasineutralErrorNorm lam nLam pLam n p ELam vLam E v t ≤
              K * lam ^ (1 - σ / 2) := by
  obtain ⟨c₀, hc₀, K₁, hK₁, lam₁, hlam₁, hlam₁_le1, hineq⟩ :=
    entropy_production_inequality hLim hκ₀ hκ₀_pos hT_pos.le hT_lim
  obtain ⟨ME, hME_nn, hE_bd⟩ := exists_electric_div_bound hLim.smooth_E hT_pos.le hT_lim
  let C₀ : ℝ := initLyapunovConst E v
  have hC₀_nn : 0 ≤ C₀ := initLyapunovConst_nonneg E v
  let M₀ : ℝ := min (1 / (2 * K₁)) (min (c₀ / (2 * K₁)) 1)
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀_half : M₀ ≤ 1 / (2 * K₁) := min_le_left _ _
  have hM₀_c₀ : M₀ ≤ c₀ / (2 * K₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hM₀_one : M₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let C : ℝ := 2 * K₁ * (C₀ + 1) * Real.exp (4 * K₁ * T)
  have hC_pos : 0 < C := by positivity
  let B : ℝ := max C₀ C + 1
  have hB_pos : 0 < B := lt_of_le_of_lt (hC₀_nn.trans (le_max_left _ _)) (lt_add_one _)
  let lam₀ : ℝ := min lam₁ (Real.sqrt (M₀ / (2 * B)))
  have hlam₀_pos : 0 < lam₀ := lt_min hlam₁ (by positivity)
  have hlam₀_le1 : lam₀ ≤ 1 := (min_le_left _ _).trans hlam₁_le1
  let K : ℝ := 10 * Real.sqrt C + 3 * Real.sqrt ME + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, lam₀, hlam₀_pos, hlam₀_le1, ?_⟩
  intro lam hlam TStar nLam pLam ΦLam pressLam ELam vLam hSol hWP hTStar σ hσ t ht
  have hlam_le1 : lam ≤ 1 := hlam.2.le.trans hlam₀_le1
  have hlam_le_lam₁ : lam ≤ lam₁ := hlam.2.le.trans (min_le_left _ _)
  have hlam_lt_sqrt : lam < Real.sqrt (M₀ / (2 * B)) := hlam.2.trans_le (min_le_right _ _)
  have hlam_sq_lt : lam ^ 2 < M₀ / (2 * B) := by
    have h1 : lam ^ 2 < (Real.sqrt (M₀ / (2 * B))) ^ 2 :=
      pow_lt_pow_left₀ hlam_lt_sqrt hlam.1.le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hBlam_lt : B * lam ^ 2 < M₀ := by
    have h1 : B * lam ^ 2 < B * (M₀ / (2 * B)) := mul_lt_mul_of_pos_left hlam_sq_lt hB_pos
    have h2 : B * (M₀ / (2 * B)) = M₀ / 2 := by field_simp
    linarith
  obtain ⟨hΓbar0_le, hΓ0_le⟩ := uniform_initial_lyapunov_bounds hSol hLim hWP hlam_le1
  have hΓ0_lt : lyapunovFunctional lam (errTotalDensity nLam pLam n p)
      (errVec ELam E) (errVec vLam v) 0 < M₀ := by
    have hC₀_le_B : C₀ ≤ B := (le_max_left C₀ C).trans (le_add_of_nonneg_right zero_le_one)
    have h1 : C₀ * lam ^ 2 ≤ B * lam ^ 2 := mul_le_mul_of_nonneg_right hC₀_le_B (sq_nonneg lam)
    exact (hΓ0_le.trans h1).trans_lt hBlam_lt
  let A : ℝ := (C₀ + 1) * lam ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hsmall : 2 * K₁ * A * Real.exp (4 * K₁ * T) < M₀ := by
    have hC_le_B : C ≤ B := (le_max_right C₀ C).trans (le_add_of_nonneg_right zero_le_one)
    have hEq : 2 * K₁ * A * Real.exp (4 * K₁ * T) = C * lam ^ 2 := by dsimp [A, C]; ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right hC_le_B (sq_nonneg lam)).trans_lt hBlam_lt
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hv_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hT_min : (T : WithTop ℝ) < min T₀ TStar := lt_min hT_lim hTStar
  have hineq' : ∀ t' ∈ Set.Icc 0 T,
      lyapunovFunctional lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t' +
        c₀ * (∫ s in (0 : ℝ)..t', dissipationFunctional lam
          (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) s) ≤
      K₁ * A + K₁ * (lyapunovFunctional lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t') ^ 2 +
        K₁ * (∫ s in (0 : ℝ)..t', lyapunovFunctional lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) s * dissipationFunctional lam
          (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) s) +
        K₁ * (∫ s in (0 : ℝ)..t', (lyapunovFunctional lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) s + (lyapunovFunctional lam
          (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) s) ^ 2)) := by
    intro t' ht'
    have hlam4 : lam ^ 4 ≤ lam ^ 2 := pow_le_pow_of_le_one hlam.1.le hlam_le1 (by norm_num)
    have hbar : initReducedFunctional lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) + lam ^ 4 ≤ A := by
      dsimp only [A]
      linarith [hΓbar0_le, hlam4]
    have hK_bar : K₁ * initReducedFunctional lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) + K₁ * lam ^ 4 ≤ K₁ * A := by
      have h1 := mul_le_mul_of_nonneg_left hbar hK₁.le
      linarith [h1]
    have hmain := hineq hlam.1 hlam_le_lam₁ hSol hTStar t' ht'
    linarith [hmain, hK_bar]
  have hboot := entropyProduction_bootstrap_single hc₀ hK₁ hT_pos.le hM₀_half hM₀_c₀ hM₀_one hA_nn
    (continuousOn_lyapunovFunctional hT_pos.le hT_min lam hz_sm hE_sm hv_sm)
    (continuousOn_dissipationFunctional hT_pos.le hT_min lam hz_sm hE_sm hv_sm)
    (fun s _ ↦ ⟨lyapunovFunctional_nonneg _ _ _ _ _, dissipationFunctional_nonneg _ _ _ _ _⟩)
    hΓ0_lt hsmall hineq' t ht
  have hΓt_bd : lyapunovFunctional lam (errTotalDensity nLam pLam n p)
      (errVec ELam E) (errVec vLam v) t ≤ C * lam ^ 2 := by
    rwa [show 2 * K₁ * A * Real.exp (4 * K₁ * T) = C * lam ^ 2 by dsimp [A, C]; ring] at hboot
  have ht_ti : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT_min ht
  have herr := quasineutralErrorNorm_le_of_lyapunov hSol hLim hlam_le1 ht_ti hME_nn hΓt_bd
    (hE_bd t ht)
  have hsqrt : Real.sqrt (C * lam ^ 2) = Real.sqrt C * lam := by
    rw [Real.sqrt_mul hC_pos.le, Real.sqrt_sq hlam.1.le]
  have hlam2_le : lam ^ 2 ≤ lam := by nlinarith [hlam.1.le, hlam_le1]
  have hlin : quasineutralErrorNorm lam nLam pLam n p ELam vLam E v t ≤ K * lam := by
    have h1 := mul_le_mul_of_nonneg_left hlam2_le (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt ME)
    dsimp only [K]
    linarith [herr, hsqrt, h1, hlam.1.le]
  have hrpow : lam ≤ lam ^ (1 - σ / 2) := by
    have h1 : lam ^ (1 : ℝ) ≤ lam ^ (1 - σ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hlam.1 hlam_le1 (by linarith [hσ.1])
    simpa using h1
  exact hlin.trans (mul_le_mul_of_nonneg_left hrpow hK_pos.le)

/-- Family form of Theorem 1.1 (eqs. (1.14)–(1.15) of
`arXiv:0905.2893v1`) on `[0, min T₀ T_*)` for a `λ`-indexed family of smooth electro-diffusion
solutions with well-prepared initial data on `(0, lam₁)`. -/
theorem theorem_1_1_quasineutral_limit_family
    {μ κ₀ lam₁ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {nLam pLam ΦLam pressLam : ℝ → ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam : ℝ → ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hlam₁ : 0 < lam₁)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    (hFam : ∀ lam ∈ Set.Ioo 0 lam₁,
      IsElectroDiffusionSolution lam μ D TStar
        (nLam lam) (pLam lam) (ΦLam lam) (pressLam lam) (ELam lam) (vLam lam) ∧
      IsWellPreparedInitialData lam D (n 0) (p 0) (v 0)
        (nLam lam 0) (pLam lam 0) (vLam lam 0) (E 0))
    {T : ℝ} (hT_pos : 0 < T) (hT_lt : (T : WithTop ℝ) < min T₀ TStar) :
    ∃ K > 0, ∃ lam₀ > 0, lam₀ ≤ lam₁ ∧
      ∀ lam ∈ Set.Ioo 0 lam₀, ∀ σ ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc 0 T,
        quasineutralErrorNorm lam (nLam lam) (pLam lam) n p (ELam lam) (vLam lam) E v t ≤
          K * lam ^ (1 - σ / 2) := by
  obtain ⟨K, hK_pos, lam₂, hlam₂, _, hmain⟩ :=
    theorem_1_1_quasineutral_limit hLim hκ₀ hκ₀_pos hT_pos (hT_lt.trans_le (min_le_left _ _))
  refine ⟨K, hK_pos, min lam₁ lam₂, lt_min hlam₁ hlam₂, min_le_left _ _, fun lam hlam ↦ ?_⟩
  obtain ⟨hSol, hWP⟩ := hFam lam ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
  exact hmain ⟨hlam.1, hlam.2.trans_le (min_le_right _ _)⟩ hSol hWP
    (hT_lt.trans_le (min_le_right _ _))

/-! ### 3. Joint Non-Vacuity Witness for Theorem 1.1 -/

private def qnlWave (x : UnitAddTorus (Fin 3)) : ℝ := (AddCircle.toCircle (x 0) : ℂ).im
private def qnlCos (x : UnitAddTorus (Fin 3)) : ℝ := (AddCircle.toCircle (x 0) : ℂ).re

private lemma qnlWave_comp_coe (y : Fin 3 → ℝ) :
    qnlWave (fun i ↦ (y i : UnitAddCircle)) = Real.sin (2 * Real.pi * y 0) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := y 0)
  rw [fourier_one] at h
  rw [qnlWave, show (AddCircle.toCircle (y 0 : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * y 0 : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

private lemma qnlCos_comp_coe (y : Fin 3 → ℝ) :
    qnlCos (fun i ↦ (y i : UnitAddCircle)) = Real.cos (2 * Real.pi * y 0) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := y 0)
  rw [fourier_one] at h
  rw [qnlCos, show (AddCircle.toCircle (y 0 : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * y 0 : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma isSmoothTorus_qnlWave : IsSmoothTorus qnlWave := by
  rw [isSmoothTorus_iff]
  rw [show torusLift qnlWave = fun y : Fin 3 → ℝ ↦ Real.sin (2 * Real.pi * y 0) from
    funext fun y ↦ by rw [torusLift_apply]; exact qnlWave_comp_coe y]
  exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0))

private lemma isSmoothTorus_qnlCos : IsSmoothTorus qnlCos := by
  rw [isSmoothTorus_iff]
  rw [show torusLift qnlCos = fun y : Fin 3 → ℝ ↦ Real.cos (2 * Real.pi * y 0) from
    funext fun y ↦ by rw [torusLift_apply]; exact qnlCos_comp_coe y]
  exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0))

private lemma torusPartDeriv_qnlWave (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv qnlWave i x =
      if i = 0 then 2 * Real.pi * qnlCos x else 0 := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [TauCeti.UnitAddTorus.torusPartDeriv_coe]
  have hcomp : (fun s : ℝ ↦ torusLift qnlWave (Function.update y i s)) =
      fun s : ℝ ↦ Real.sin (2 * Real.pi * (if i = 0 then s else y 0)) := by
    funext s
    rw [torusLift_apply, qnlWave_comp_coe]
    split_ifs with hi
    · subst hi; simp
    · simp [Function.update_of_ne (Ne.symm hi)]
  have hderiv : HasDerivAt (fun s : ℝ ↦ torusLift qnlWave (Function.update y i s))
      (if i = 0 then 2 * Real.pi * Real.cos (2 * Real.pi * y 0) else 0) (y i) := by
    rw [hcomp]; split_ifs with hi
    · subst hi
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) (y 0) := by
        simpa using (hasDerivAt_id (y 0)).const_mul (2 * Real.pi)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * y 0) * (2 * Real.pi)) (y 0) :=
        (Real.hasDerivAt_sin (2 * Real.pi * y 0)).comp (y 0) hlin
      simpa [mul_comm] using hd
    · simpa using hasDerivAt_const (y i) (Real.sin (2 * Real.pi * y 0))
  rw [hderiv.deriv]; split_ifs with hi
  · rw [qnlCos_comp_coe]
  · rfl

private lemma torusPartDeriv_qnlCos (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv qnlCos i x =
      if i = 0 then -(2 * Real.pi * qnlWave x) else 0 := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [TauCeti.UnitAddTorus.torusPartDeriv_coe]
  have hcomp : (fun s : ℝ ↦ torusLift qnlCos (Function.update y i s)) =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * (if i = 0 then s else y 0)) := by
    funext s
    rw [torusLift_apply, qnlCos_comp_coe]
    split_ifs with hi
    · subst hi; simp
    · simp [Function.update_of_ne (Ne.symm hi)]
  have hderiv : HasDerivAt (fun s : ℝ ↦ torusLift qnlCos (Function.update y i s))
      (if i = 0 then -(2 * Real.pi * Real.sin (2 * Real.pi * y 0)) else 0) (y i) := by
    rw [hcomp]; split_ifs with hi
    · subst hi
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) (y 0) := by
        simpa using (hasDerivAt_id (y 0)).const_mul (2 * Real.pi)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
          (-Real.sin (2 * Real.pi * y 0) * (2 * Real.pi)) (y 0) :=
        (Real.hasDerivAt_cos (2 * Real.pi * y 0)).comp (y 0) hlin
      simpa [mul_comm] using hd
    · simpa using hasDerivAt_const (y i) (Real.cos (2 * Real.pi * y 0))
  rw [hderiv.deriv]; split_ifs with hi
  · rw [qnlWave_comp_coe]
  · rfl

private lemma torusLaplacian_qnlWave (x : UnitAddTorus (Fin 3)) :
    torusLaplacian qnlWave x = -(4 * Real.pi ^ 2) * qnlWave x := by
  have hpt_const : ∀ (c : ℝ) (i : Fin 3) (z : UnitAddTorus (Fin 3)),
      TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i z = 0 := fun c i z ↦ by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]; exact deriv_const 0 c
  rw [torusLaplacian_apply, Fin.sum_univ_three]
  have h0 : TauCeti.UnitAddTorus.torusPartDeriv
      (TauCeti.UnitAddTorus.torusPartDeriv qnlWave 0) 0 x =
      -(4 * Real.pi ^ 2) * qnlWave x := by
    rw [show TauCeti.UnitAddTorus.torusPartDeriv qnlWave 0 =
        fun y ↦ (2 * Real.pi) * qnlCos y from
      funext fun y ↦ by rw [torusPartDeriv_qnlWave 0 y]; simp,
      torusPartDeriv_const_mul isSmoothTorus_qnlCos (2 * Real.pi) 0 x,
      torusPartDeriv_qnlCos 0 x]
    simp only [↓reduceIte]; ring
  have h1 : TauCeti.UnitAddTorus.torusPartDeriv
      (TauCeti.UnitAddTorus.torusPartDeriv qnlWave 1) 1 x = 0 := by
    rw [show TauCeti.UnitAddTorus.torusPartDeriv qnlWave 1 = fun _ ↦ 0 from
      funext fun y ↦ by rw [torusPartDeriv_qnlWave 1 y]; simp, hpt_const]
  have h2 : TauCeti.UnitAddTorus.torusPartDeriv
      (TauCeti.UnitAddTorus.torusPartDeriv qnlWave 2) 2 x = 0 := by
    rw [show TauCeti.UnitAddTorus.torusPartDeriv qnlWave 2 = fun _ ↦ 0 from
      funext fun y ↦ by rw [torusPartDeriv_qnlWave 2 y]; simp, hpt_const]
  rw [h0, h1, h2]; ring

/-- Joint non-vacuity witness for `theorem_1_1_quasineutral_limit` on the nontrivial smooth 3D
torus diffusion family `n(t, x) = p(t, x) = exp(-4π²t) sin(2πx₀) + 2`, `D = Φ = E = v = 0`,
with `κ₀ = 2`, `T = 1`, and spatially non-constant initial data (`n 0 x ≠ n 0 y`). -/
theorem theorem_1_1_quasineutral_limit_witness :
    ∃ (μ κ₀ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
      (n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ)
      (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ)
      (K lam₀ : ℝ),
      0 < κ₀ ∧ 0 < K ∧ 0 < lam₀ ∧ lam₀ ≤ 1 ∧
      IsQuasineutralLimitSolution μ D ⊤ n p Φ press E v ∧
      (∀ s ∈ timeInterval ⊤, ∀ x, κ₀ ≤ n s x + p s x) ∧
      (∃ x y, n 0 x ≠ n 0 y) ∧
      (∀ lam ∈ Set.Ioo 0 lam₀,
        IsElectroDiffusionSolution lam μ D ⊤ n p Φ press E v ∧
        IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (n 0) (p 0) (v 0) (E 0) ∧
        ∀ σ ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          quasineutralErrorNorm lam n p n p E v E v t ≤ K * lam ^ (1 - σ / 2)) := by
  let μ : ℝ := 1; let κ₀ : ℝ := 2
  let D : UnitAddTorus (Fin 3) → ℝ := fun _ ↦ 0
  let n : ℝ → UnitAddTorus (Fin 3) → ℝ :=
    fun t x ↦ Real.exp (-(4 * Real.pi ^ 2) * t) * qnlWave x + 2
  let Φ : ℝ → UnitAddTorus (Fin 3) → ℝ := fun _ _ ↦ 0
  let E : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun _ _ _ ↦ 0
  have hpt_const : ∀ (c : ℝ) (i : Fin 3) (x : UnitAddTorus (Fin 3)),
      TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i x = 0 := fun c i x ↦ by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]; exact deriv_const 0 c
  have hgrad0 : ∀ x j, torusGrad (fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)) x j = 0 :=
    fun x j ↦ by rw [torusGrad_apply]; exact hpt_const 0 j x
  have hdiv0 : ∀ x, torusDiv (fun (_ : UnitAddTorus (Fin 3)) (_ : Fin 3) ↦ (0 : ℝ)) x = 0 :=
    fun x ↦ by rw [torusDiv_apply]; exact Finset.sum_eq_zero fun j _ ↦ hpt_const 0 j x
  have hlap_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)),
      torusLaplacian (fun _ ↦ c) x = 0 := fun c x ↦ by
    simp only [torusLaplacian_apply, show TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) =
      fun _ _ ↦ 0 from funext fun _ ↦ funext fun y ↦ hpt_const c _ y, hpt_const,
      Finset.sum_const_zero]
  have hn_sm : IsSmoothOnTimeTorus ⊤ n := by
    rw [isSmoothOnTimeTorus_iff]
    have hfun : (fun p : ℝ × (Fin 3 → ℝ) ↦ n p.1 (fun i ↦ (p.2 i : UnitAddCircle))) =
        fun p : ℝ × (Fin 3 → ℝ) ↦
          Real.exp (-(4 * Real.pi ^ 2) * p.1) * Real.sin (2 * Real.pi * p.2 0) + 2 := by
      funext p; dsimp only [n]; rw [qnlWave_comp_coe]
    rw [hfun]
    have h1 := Real.contDiff_exp.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × (Fin 3 → ℝ) ↦
      -(4 * Real.pi ^ 2)).mul contDiff_fst)
    have h2 := Real.contDiff_sin.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × (Fin 3 → ℝ) ↦
      2 * Real.pi).mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd))
    exact ((h1.mul h2).add contDiff_const).contDiffOn
  have h0_sm : IsSmoothOnTimeTorus ⊤ (fun _ _ ↦ (0 : ℝ)) := isSmoothOnTimeTorus_const ⊤ 0
  have hV0_sm : IsSmoothVecOnTimeTorus ⊤ (fun _ _ _ ↦ (0 : ℝ)) :=
    (isSmoothVecOnTimeTorus_iff _ _).2 fun _ ↦ h0_sm
  have hD_sm : IsSmoothTorus D := isSmoothTorus_const 0
  have hn_dt : ∀ t ∈ timeInterval (⊤ : WithTop ℝ), ∀ x,
      timeDeriv n t x = -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * qnlWave x :=
    fun t ht x ↦ by
      have hderiv : HasDerivWithinAt (fun s ↦ n s x)
          (-(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * qnlWave x)
          (Set.Ici 0) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2) * s))
            (-(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -(4 * Real.pi ^ 2) * s) (-(4 * Real.pi ^ 2)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2))
          have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2) * s))
              (Real.exp (-(4 * Real.pi ^ 2) * t) * -(4 * Real.pi ^ 2)) t :=
            (Real.hasDerivAt_exp (-(4 * Real.pi ^ 2) * t)).comp t hlin
          simpa [mul_comm] using hd
        simpa [n, mul_assoc] using ((h1.mul_const (qnlWave x)).add_const 2).hasDerivWithinAt
          (s := Set.Ici 0)
      have hdt := (hasDerivWithinAt_timeDeriv hn_sm ht x).derivWithin
        (uniqueDiffOn_Ici 0 t (mem_timeInterval_iff.1 ht).1)
      have hdt2 := hderiv.derivWithin (uniqueDiffOn_Ici 0 t (mem_timeInterval_iff.1 ht).1)
      exact hdt.symm.trans hdt2
  have hn_lap : ∀ t : ℝ, ∀ x,
      torusLaplacian (n t) x =
        -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * qnlWave x := fun t x ↦ by
    have hfun : n t = fun y ↦ Real.exp (-(4 * Real.pi ^ 2) * t) * qnlWave y + 2 := rfl
    rw [hfun, torusLaplacian_add (isSmoothTorus_qnlWave.smul _) (isSmoothTorus_const 2) x,
      torusLaplacian_const_mul isSmoothTorus_qnlWave _ x, hlap_const 2 x,
      torusLaplacian_qnlWave x]; ring
  have hLim : IsQuasineutralLimitSolution μ D ⊤ n n Φ Φ E v := by
    rw [isQuasineutralLimitSolution_iff]
    refine ⟨⟨by norm_num, by simp⟩, hD_sm,
      ⟨hn_sm, hn_sm, h0_sm, h0_sm, hV0_sm, hV0_sm⟩, fun _ _ _ _ ↦ by simp [E, Φ], ?_,
      ?_, fun _ _ _ ↦ by simp [D], ?_, fun _ _ _ ↦ by simp [v]⟩
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j + n t y * E t y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [E, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j - n t y * E t y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [E, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x k
      rw [vecTimeDeriv_apply, timeDeriv_of_spatial (fun _ ↦ 0) (mem_timeInterval_iff.1 ht).1 x,
        torusVecLaplacian_apply, hlap_const 0 x, hgrad0 x k]
      simp [torusAdvect_apply, v, E]
  have hκ₀ : ∀ s ∈ timeInterval (⊤ : WithTop ℝ), ∀ x, κ₀ ≤ n s x + n s x := by
    intro s hs x
    obtain ⟨y, rfl⟩ := surjective_coe x
    have hs0 : 0 ≤ s := (mem_timeInterval_iff.1 hs).1
    have hexp_le : Real.exp (-(4 * Real.pi ^ 2) * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg Real.pi]
    have hexp_nn : 0 ≤ Real.exp (-(4 * Real.pi ^ 2) * s) := Real.exp_nonneg _
    have hwave_ge : -1 ≤ qnlWave (fun i ↦ (y i : UnitAddCircle)) := by
      rw [qnlWave_comp_coe]; exact Real.neg_one_le_sin _
    have hprod : -1 ≤ Real.exp (-(4 * Real.pi ^ 2) * s) *
        qnlWave (fun i ↦ (y i : UnitAddCircle)) := by
      nlinarith
    dsimp only [n, κ₀]
    linarith
  have hnonconst : ∃ x y, n 0 x ≠ n 0 y := by
    refine ⟨0, fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0, ?_⟩
    have h0val : n 0 0 = 2 := by
      dsimp only [n]
      rw [show (0 : UnitAddTorus (Fin 3)) = fun i ↦ ((0 : ℝ) : UnitAddCircle) from rfl,
        qnlWave_comp_coe (fun _ ↦ 0)]; simp
    have h1val : n 0 (fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0) = 3 := by
      dsimp only [n]
      rw [show (fun i : Fin 3 ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0) =
          fun i : Fin 3 ↦ ((if i = 0 then (1 / 4 : ℝ) else 0 : ℝ) : UnitAddCircle) from
        funext fun i ↦ by split_ifs <;> simp, qnlWave_comp_coe]
      simp only [↓reduceIte, mul_zero, Real.exp_zero, one_mul]
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    rw [h0val, h1val]; norm_num
  have hSol_all : ∀ {lam : ℝ}, 0 < lam →
      IsElectroDiffusionSolution lam μ D ⊤ n n Φ Φ E v := fun {lam} hlam ↦ by
    rw [isElectroDiffusionSolution_iff]
    refine ⟨⟨hlam, by norm_num, by simp⟩, hD_sm,
      ⟨hn_sm, hn_sm, h0_sm, h0_sm, hV0_sm, hV0_sm⟩, fun _ _ _ _ ↦ by simp [E, Φ], ?_,
      ?_, fun _ _ _ ↦ by simp [Φ, D], ?_, fun _ _ _ ↦ by simp [v]⟩
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j - n t y * torusGrad (Φ t) y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [Φ, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j + n t y * torusGrad (Φ t) y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [Φ, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x k
      rw [vecTimeDeriv_apply, timeDeriv_of_spatial (fun _ ↦ 0) (mem_timeInterval_iff.1 ht).1 x,
        torusVecLaplacian_apply, hlap_const 0 x, hgrad0 x k]
      simp [torusAdvect_apply, v]
  have hWP_all : ∀ lam : ℝ,
      IsWellPreparedInitialData lam D (n 0) (n 0) (v 0) (n 0) (n 0) (v 0) (E 0) := fun lam ↦ by
    rw [isWellPreparedInitialData_iff]
    exact ⟨by simp [D], fun _ ↦ by simp [v], fun _ ↦ rfl,
      fun x ↦ by dsimp only [E]; rw [hdiv0 x, mul_zero, add_zero], fun _ _ ↦ rfl⟩
  obtain ⟨K, hK, lam₀, hlam₀, hlam₀_le1, hmain⟩ :=
    theorem_1_1_quasineutral_limit hLim hκ₀ (by norm_num) (T := 1) zero_lt_one
      (WithTop.coe_lt_top 1)
  refine ⟨μ, κ₀, D, n, n, Φ, Φ, E, v, K, lam₀, by norm_num, hK, hlam₀, hlam₀_le1, hLim, hκ₀,
    hnonconst, fun lam hlam ↦ ⟨hSol_all hlam.1, hWP_all lam, fun σ hσ t ht ↦
      hmain hlam (hSol_all hlam.1) (hWP_all lam) (WithTop.coe_lt_top 1) σ hσ t ht⟩⟩

end MainTheorem

end Papers.arxiv_0905_2893
