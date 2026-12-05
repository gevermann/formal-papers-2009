module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.ODE.Gronwall

/-!
# Generalized Entropy-Production Grönwall Bootstrap

This module formalizes the generalized Grönwall bootstrap argument used to close the relative
entropy-production integral inequality for the quasineutral limit of the electro-diffusion model on
compact time intervals `[0, T]`.

## Main declarations

* `Papers.arxiv_0905_2893.entropyProduction_bootstrap_single`:
  single-parameter bootstrap bound on `[0, T]` derived via connectedness of `[0, T]` and
  `TauCeti.le_mul_exp_of_le_add_mul_integral`.
* `Papers.arxiv_0905_2893.entropyProduction_gronwall_quadratic`:
  uniform $O(\lambda^2)$ bootstrap bound across small parameters $\lambda \in (0, \lambda_0)$.
* `Papers.arxiv_0905_2893.entropyProduction_gronwall_sigma`:
  sharp $O(\lambda^{2 - \sigma})$ bound for each fixed $\sigma \in (0, 2)$.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Lemma 3.1, eqs. (3.8), (3.10), (3.11):
    `Papers.arxiv_0905_2893.entropyProduction_bootstrap_single`,
    `Papers.arxiv_0905_2893.entropyProduction_gronwall_quadratic`,
    `Papers.arxiv_0905_2893.entropyProduction_gronwall_sigma`

-/

public section

open Set MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_0905_2893

/-- On `[0, b] ⊆ [0, T]`, if continuous nonnegative functions `Gamma` and `G` satisfy the
entropy-production integral inequality with `0 < c₀`, `0 < K`, and `0 ≤ A`, together with the a
priori bound `Gamma s ≤ M₀` on `[0, b]` for `M₀ ≤ 1 / (2 * K)`, `M₀ ≤ c₀ / (2 * K)`, and
`M₀ ≤ 1`, then Grönwall's inequality upgrades the bound to `2 * K * A * Real.exp (4 * K * T)` on
`[0, b]`. -/
private lemma bootstrap_on_subinterval {c₀ K T M₀ A b : ℝ} {Gamma G : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hK : 0 < K) (hM₀_half : M₀ ≤ 1 / (2 * K))
    (hM₀_c₀ : M₀ ≤ c₀ / (2 * K)) (hM₀_one : M₀ ≤ 1) (hA : 0 ≤ A)
    (hb : b ∈ Icc 0 T)
    (hGamma_cont : ContinuousOn Gamma (Icc 0 T)) (hG_cont : ContinuousOn G (Icc 0 T))
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ Gamma t ∧ 0 ≤ G t)
    (hineq : ∀ t ∈ Icc 0 T,
      Gamma t + c₀ * (∫ s in (0 : ℝ)..t, G s) ≤
        K * A + K * (Gamma t) ^ 2 + K * (∫ s in (0 : ℝ)..t, Gamma s * G s) +
          K * (∫ s in (0 : ℝ)..t, (Gamma s + (Gamma s) ^ 2)))
    (hM₀_bound : ∀ s ∈ Icc 0 b, Gamma s ≤ M₀) :
    ∀ t ∈ Icc 0 b, Gamma t ≤ 2 * K * A * Real.exp (4 * K * T) := by
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  have hG_int_b : IntervalIntegrable G volume 0 b :=
    (hG_cont.mono hsub).intervalIntegrable_of_Icc hb.1
  have hGamma_int_b : IntervalIntegrable Gamma volume 0 b :=
    (hGamma_cont.mono hsub).intervalIntegrable_of_Icc hb.1
  have hlin : ∀ t ∈ Icc 0 b, Gamma t ≤ 2 * K * A + 4 * K * (∫ s in (0 : ℝ)..t, Gamma s) := by
    intro t ht
    have htT : t ∈ Icc 0 T := hsub ht
    have hsub_t : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have hG_int : IntervalIntegrable G volume 0 t :=
      hG_int_b.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hb.1]; exact hsub_t)
    have hGamma_int : IntervalIntegrable Gamma volume 0 t :=
      hGamma_int_b.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hb.1]; exact hsub_t)
    have hGG_int : IntervalIntegrable (fun s ↦ Gamma s * G s) volume 0 t :=
      ((hGamma_cont.mono (hsub_t.trans hsub)).mul
        (hG_cont.mono (hsub_t.trans hsub))).intervalIntegrable_of_Icc ht.1
    have hG2_int : IntervalIntegrable (fun s ↦ Gamma s + (Gamma s) ^ 2) volume 0 t :=
      ((hGamma_cont.mono (hsub_t.trans hsub)).add
        ((hGamma_cont.mono (hsub_t.trans hsub)).pow 2)).intervalIntegrable_of_Icc ht.1
    have hGt_nn : 0 ≤ Gamma t := (hnonneg t htT).1
    have hGt_le : Gamma t ≤ M₀ := hM₀_bound t ht
    have hKM₀_half : K * M₀ ≤ 1 / 2 := by
      have h1 : M₀ * (2 * K) ≤ 1 := (le_div_iff₀ (by positivity)).mp hM₀_half
      have h2 : M₀ * (2 * K) = 2 * (K * M₀) := by ring
      linarith
    have hKM₀_c₀ : K * M₀ ≤ c₀ / 2 := by
      have h1 : M₀ * (2 * K) ≤ c₀ := (le_div_iff₀ (by positivity)).mp hM₀_c₀
      have h2 : M₀ * (2 * K) = 2 * (K * M₀) := by ring
      linarith
    have hKM₀_le_c₀ : K * M₀ ≤ c₀ := by linarith
    have hsq_t : K * (Gamma t) ^ 2 ≤ (1 / 2 : ℝ) * Gamma t := by
      calc K * (Gamma t) ^ 2 = (K * Gamma t) * Gamma t := by ring
        _ ≤ (K * M₀) * Gamma t := by gcongr
        _ ≤ (1 / 2 : ℝ) * Gamma t := by gcongr
    have hint_GG : ∫ s in (0 : ℝ)..t, Gamma s * G s ≤ M₀ * (∫ s in (0 : ℝ)..t, G s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 hGG_int (hG_int.const_mul M₀) ?_
      intro s hs
      have hsT : s ∈ Icc 0 T := hsub (hsub_t hs)
      exact mul_le_mul_of_nonneg_right (hM₀_bound s (hsub_t hs)) (hnonneg s hsT).2
    have hG_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, G s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ (hnonneg s (hsub (hsub_t hs))).2
    have hK_GG : K * (∫ s in (0 : ℝ)..t, Gamma s * G s) ≤ c₀ * (∫ s in (0 : ℝ)..t, G s) := by
      calc K * (∫ s in (0 : ℝ)..t, Gamma s * G s)
          ≤ K * (M₀ * (∫ s in (0 : ℝ)..t, G s)) := mul_le_mul_of_nonneg_left hint_GG hK.le
        _ = (K * M₀) * (∫ s in (0 : ℝ)..t, G s) := by ring
        _ ≤ c₀ * (∫ s in (0 : ℝ)..t, G s) :=
            mul_le_mul_of_nonneg_right hKM₀_le_c₀ hG_int_nn
    have hint_G2 : ∫ s in (0 : ℝ)..t, (Gamma s + (Gamma s) ^ 2) ≤
        2 * (∫ s in (0 : ℝ)..t, Gamma s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 hG2_int (hGamma_int.const_mul 2) ?_
      intro s hs
      have hs_nn : 0 ≤ Gamma s := (hnonneg s (hsub (hsub_t hs))).1
      have hs_le1 : Gamma s ≤ 1 := (hM₀_bound s (hsub_t hs)).trans hM₀_one
      nlinarith
    have hK_G2 : K * (∫ s in (0 : ℝ)..t, (Gamma s + (Gamma s) ^ 2)) ≤
        2 * K * (∫ s in (0 : ℝ)..t, Gamma s) := by
      calc K * (∫ s in (0 : ℝ)..t, (Gamma s + (Gamma s) ^ 2))
          ≤ K * (2 * (∫ s in (0 : ℝ)..t, Gamma s)) := mul_le_mul_of_nonneg_left hint_G2 hK.le
        _ = 2 * K * (∫ s in (0 : ℝ)..t, Gamma s) := by ring
    have hmain := hineq t htT
    have hhalf : (1 / 2 : ℝ) * Gamma t ≤ K * A + 2 * K * (∫ s in (0 : ℝ)..t, Gamma s) := by
      linarith
    calc Gamma t = 2 * ((1 / 2 : ℝ) * Gamma t) := by ring
      _ ≤ 2 * (K * A + 2 * K * (∫ s in (0 : ℝ)..t, Gamma s)) :=
          mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = 2 * K * A + 4 * K * (∫ s in (0 : ℝ)..t, Gamma s) := by ring
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral (hGamma_cont.mono hsub)
    (by positivity : (0 : ℝ) ≤ 4 * K) hlin
  intro t ht
  have htT : t ∈ Icc 0 T := hsub ht
  calc Gamma t ≤ 2 * K * A * Real.exp (4 * K * (t - 0)) := hgron t ht
    _ ≤ 2 * K * A * Real.exp (4 * K * T) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left htT.2 (by positivity)))
          (by positivity)

/-- **Single-parameter entropy-production Grönwall bootstrap.**
If `Gamma` and `G` are continuous and nonnegative on `[0, T]` (`0 ≤ T`), satisfy the quadratic
entropy-production integral inequality with `0 < c₀`, `0 < K`, and `0 ≤ A`, and satisfy the
smallness conditions `Gamma 0 < M₀` and `2 * K * A * Real.exp (4 * K * T) < M₀` for a threshold
`M₀` satisfying `M₀ ≤ 1 / (2 * K)`, `M₀ ≤ c₀ / (2 * K)`, and `M₀ ≤ 1`, then
`Gamma t ≤ 2 * K * A * Real.exp (4 * K * T)` for all `t ∈ [0, T]`. -/
theorem entropyProduction_bootstrap_single {c₀ K T M₀ A : ℝ} {Gamma G : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hK : 0 < K) (hT : 0 ≤ T)
    (hM₀_half : M₀ ≤ 1 / (2 * K)) (hM₀_c₀ : M₀ ≤ c₀ / (2 * K))
    (hM₀_one : M₀ ≤ 1) (hA : 0 ≤ A)
    (hGamma_cont : ContinuousOn Gamma (Icc 0 T)) (hG_cont : ContinuousOn G (Icc 0 T))
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ Gamma t ∧ 0 ≤ G t)
    (hGamma0 : Gamma 0 < M₀) (hsmall : 2 * K * A * Real.exp (4 * K * T) < M₀)
    (hineq : ∀ t ∈ Icc 0 T,
      Gamma t + c₀ * (∫ s in (0 : ℝ)..t, G s) ≤
        K * A + K * (Gamma t) ^ 2 + K * (∫ s in (0 : ℝ)..t, Gamma s * G s) +
          K * (∫ s in (0 : ℝ)..t, (Gamma s + (Gamma s) ^ 2))) :
    ∀ t ∈ Icc 0 T, Gamma t ≤ 2 * K * A * Real.exp (4 * K * T) := by
  let S : Set ℝ := {t ∈ Icc 0 T | ∀ s ∈ Icc 0 t, Gamma s ≤ M₀}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT⟩, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0]
    exact hGamma0.le
  have hS_sub : S ⊆ Icc 0 T := fun _ ht ↦ ht.1
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_ge : 0 ≤ tstar := le_csSup hS_bdd h0S
  have htstar_le : tstar ≤ T := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
  have htstar_mem : tstar ∈ Icc 0 T := ⟨htstar_ge, htstar_le⟩
  have htstar_bound : ∀ s ∈ Icc 0 tstar, Gamma s ≤ M₀ := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hcl : tstar ∈ closure S := csSup_mem_closure ⟨0, h0S⟩ hS_bdd
      have hGamma_le_on_S : ∀ x ∈ S, Gamma x ≤ M₀ := fun x hx ↦ hx.2 x ⟨hx.1.1, le_rfl⟩
      have hlim : Filter.Tendsto Gamma (𝓝[S] tstar) (𝓝 (Gamma tstar)) :=
        (hGamma_cont tstar htstar_mem).mono_left (nhdsWithin_mono tstar hS_sub)
      exact le_of_tendsto (hx := mem_closure_iff_nhdsWithin_neBot.mp hcl) hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hGamma_le_on_S x hx)
    · obtain ⟨b, hbS, hsb⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
      exact hbS.2 s ⟨hs.1, hsb.le⟩
  have htstar_eq : tstar = T := by
    by_contra hne
    have hlt : tstar < T := lt_of_le_of_ne htstar_le hne
    have hGamma_tstar_lt : Gamma tstar < M₀ := by
      have hle := bootstrap_on_subinterval hc₀ hK hM₀_half hM₀_c₀ hM₀_one hA htstar_mem
        hGamma_cont hG_cont hnonneg hineq htstar_bound tstar ⟨htstar_ge, le_rfl⟩
      exact hle.trans_lt hsmall
    have hcont_at : ContinuousWithinAt Gamma (Icc 0 T) tstar := hGamma_cont tstar htstar_mem
    have hopen : Iio M₀ ∈ 𝓝 (Gamma tstar) := Iio_mem_nhds hGamma_tstar_lt
    have hnhds : Gamma ⁻¹' Iio M₀ ∈ 𝓝[Icc 0 T] tstar := hcont_at.preimage_mem_nhdsWithin hopen
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨ε, hε_pos, hε⟩ := hnhds
    let t₁ : ℝ := min T (tstar + ε / 2)
    have ht₁_gt : tstar < t₁ := lt_min hlt (by linarith)
    have ht₁_mem : t₁ ∈ Icc 0 T := ⟨htstar_ge.trans ht₁_gt.le, min_le_left _ _⟩
    have ht₁_in_S : t₁ ∈ S := by
      refine ⟨ht₁_mem, fun s hs ↦ ?_⟩
      rcases le_or_gt s tstar with hle | hgt
      · exact htstar_bound s ⟨hs.1, hle⟩
      · have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₁_mem.2⟩
        have hdist : dist s tstar < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          have : s ≤ tstar + ε / 2 := hs.2.trans (min_le_right _ _)
          linarith
        exact (hε ⟨hdist, hsT⟩).le
    have : t₁ ≤ tstar := le_csSup hS_bdd ht₁_in_S
    linarith
  have hT_bound : ∀ s ∈ Icc 0 T, Gamma s ≤ M₀ := by
    rw [← htstar_eq]
    exact htstar_bound
  exact bootstrap_on_subinterval hc₀ hK hM₀_half hM₀_c₀ hM₀_one hA ⟨hT, le_rfl⟩
    hGamma_cont hG_cont hnonneg hineq hT_bound

/-- **Uniform quadratic Grönwall bootstrap.**
For `0 < c₀`, `0 < K`, `0 < Kbar`, `0 < T`, and `0 < lam₁`, if for every `lam ∈ (0, lam₁)` the
functions `Gamma lam` and `G lam` are continuous and nonnegative on `[0, T]`, satisfy the `O(λ²)`
initial bounds `Gamma lam 0 ≤ C₀ * lam ^ 2` and `GammaBar0 lam ≤ Kbar * lam ^ 2`, and satisfy the
relative entropy-production integral inequality on `[0, T]`, then there exist `C > 0` and
`0 < lam₀ ≤ lam₁` such that `Gamma lam t ≤ C * lam ^ 2` uniformly for `lam ∈ (0, lam₀)` and
`t ∈ [0, T]`. -/
theorem entropyProduction_gronwall_quadratic {c₀ K C₀ Kbar T lam₁ : ℝ}
    {Gamma G : ℝ → ℝ → ℝ} {GammaBar0 : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hK : 0 < K) (hKbar : 0 < Kbar)
    (hT : 0 < T) (hlam₁ : 0 < lam₁)
    (hGamma_cont : ∀ lam ∈ Ioo 0 lam₁, ContinuousOn (Gamma lam) (Icc 0 T))
    (hG_cont : ∀ lam ∈ Ioo 0 lam₁, ContinuousOn (G lam) (Icc 0 T))
    (hnonneg : ∀ lam ∈ Ioo 0 lam₁, ∀ t ∈ Icc 0 T, 0 ≤ Gamma lam t ∧ 0 ≤ G lam t)
    (hinit : ∀ lam ∈ Ioo 0 lam₁, Gamma lam 0 ≤ C₀ * lam ^ 2 ∧ GammaBar0 lam ≤ Kbar * lam ^ 2)
    (hineq : ∀ lam ∈ Ioo 0 lam₁, ∀ t ∈ Icc 0 T,
      Gamma lam t + c₀ * (∫ s in (0 : ℝ)..t, G lam s) ≤
        K * GammaBar0 lam + K * (Gamma lam t) ^ 2 + K * lam ^ 4 +
          K * (∫ s in (0 : ℝ)..t, Gamma lam s * G lam s) +
          K * (∫ s in (0 : ℝ)..t, (Gamma lam s + (Gamma lam s) ^ 2))) :
    ∃ C > 0, ∃ lam₀ > 0, lam₀ ≤ lam₁ ∧
      ∀ lam ∈ Ioo 0 lam₀, ∀ t ∈ Icc 0 T, Gamma lam t ≤ C * lam ^ 2 := by
  let M₀ : ℝ := min (1 / (2 * K)) (min (c₀ / (2 * K)) 1)
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀_half : M₀ ≤ 1 / (2 * K) := min_le_left _ _
  have hM₀_c₀ : M₀ ≤ c₀ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hM₀_one : M₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let C : ℝ := 2 * K * (Kbar + 1) * Real.exp (4 * K * T)
  have hC_pos : 0 < C := by positivity
  let B : ℝ := max (max C₀ 0) C + 1
  have hB_pos : 0 < B :=
    lt_of_le_of_lt ((le_max_right C₀ 0).trans (le_max_left _ C)) (lt_add_one _)
  let lam₀ : ℝ := min (min lam₁ 1) (Real.sqrt (M₀ / (2 * B)))
  have hlam₀_pos : 0 < lam₀ := by positivity
  have hlam₀_le : lam₀ ≤ lam₁ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨C, hC_pos, lam₀, hlam₀_pos, hlam₀_le, fun lam hlam t ht ↦ ?_⟩
  have hlam_in : lam ∈ Ioo 0 lam₁ := ⟨hlam.1, hlam.2.trans_le hlam₀_le⟩
  have hlam_le1 : lam ≤ 1 := hlam.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlam_lt_sqrt : lam < Real.sqrt (M₀ / (2 * B)) := hlam.2.trans_le (min_le_right _ _)
  have hlam_sq_lt : lam ^ 2 < M₀ / (2 * B) := by
    have h1 : lam ^ 2 < (Real.sqrt (M₀ / (2 * B))) ^ 2 :=
      pow_lt_pow_left₀ hlam_lt_sqrt hlam.1.le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hBlam_lt : B * lam ^ 2 < M₀ := by
    have h1 : B * lam ^ 2 < B * (M₀ / (2 * B)) := mul_lt_mul_of_pos_left hlam_sq_lt hB_pos
    have h2 : B * (M₀ / (2 * B)) = M₀ / 2 := by field_simp
    linarith
  have hGamma0_lt : Gamma lam 0 < M₀ := by
    have hC₀_le_B : C₀ ≤ B :=
      ((le_max_left C₀ 0).trans (le_max_left _ C)).trans (le_add_of_nonneg_right zero_le_one)
    have h1 : C₀ * lam ^ 2 ≤ B * lam ^ 2 := mul_le_mul_of_nonneg_right hC₀_le_B (sq_nonneg lam)
    exact ((hinit lam hlam_in).1.trans h1).trans_lt hBlam_lt
  let A : ℝ := (Kbar + 1) * lam ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hsmall : 2 * K * A * Real.exp (4 * K * T) < M₀ := by
    have hC_le_B : C ≤ B :=
      (le_max_right (max C₀ 0) C).trans (le_add_of_nonneg_right zero_le_one)
    have hEq : 2 * K * A * Real.exp (4 * K * T) = C * lam ^ 2 := by dsimp [A, C]; ring
    rw [hEq]
    have h1 : C * lam ^ 2 ≤ B * lam ^ 2 := mul_le_mul_of_nonneg_right hC_le_B (sq_nonneg lam)
    exact h1.trans_lt hBlam_lt
  have hineq' : ∀ t ∈ Icc 0 T,
      Gamma lam t + c₀ * (∫ s in (0 : ℝ)..t, G lam s) ≤
        K * A + K * (Gamma lam t) ^ 2 + K * (∫ s in (0 : ℝ)..t, Gamma lam s * G lam s) +
          K * (∫ s in (0 : ℝ)..t, (Gamma lam s + (Gamma lam s) ^ 2)) := by
    intro t' ht'
    have hlam4 : lam ^ 4 ≤ lam ^ 2 :=
      pow_le_pow_of_le_one hlam.1.le hlam_le1 (by norm_num)
    have hbar : GammaBar0 lam + lam ^ 4 ≤ A := by
      calc GammaBar0 lam + lam ^ 4 ≤ Kbar * lam ^ 2 + lam ^ 2 :=
            add_le_add (hinit lam hlam_in).2 hlam4
        _ = A := by dsimp [A]; ring
    have hKbar_le : K * GammaBar0 lam + K * lam ^ 4 ≤ K * A := by
      calc K * GammaBar0 lam + K * lam ^ 4 = K * (GammaBar0 lam + lam ^ 4) := by ring
        _ ≤ K * A := mul_le_mul_of_nonneg_left hbar hK.le
    have hmain := hineq lam hlam_in t' ht'
    linarith
  have hres := entropyProduction_bootstrap_single hc₀ hK hT.le hM₀_half hM₀_c₀ hM₀_one
    hA_nn (hGamma_cont lam hlam_in) (hG_cont lam hlam_in) (hnonneg lam hlam_in) hGamma0_lt
    hsmall hineq' t ht
  have hEq : 2 * K * A * Real.exp (4 * K * T) = C * lam ^ 2 := by dsimp [A, C]; ring
  rwa [hEq] at hres

/-- **Sharp `O(λ^{2 - σ})` entropy-production Grönwall bound.**
For `0 < c₀`, `0 < K`, `0 < Kbar`, `0 < T`, `0 < lam₁`, and `σ ∈ (0, 2)`, if for every
`lam ∈ (0, lam₁)` the functions `Gamma lam` and `G lam` are continuous and nonnegative on `[0, T]`,
satisfy `Gamma lam 0 ≤ C₀ * lam ^ 2` and `GammaBar0 lam ≤ Kbar * lam ^ 2`, and satisfy the relative
entropy-production integral inequality on `[0, T]`, then there exists `0 < lam₀ ≤ lam₁` such that
`Gamma lam t ≤ Kbar * lam ^ (2 - σ)` for all `lam ∈ (0, lam₀)` and `t ∈ [0, T]`. -/
theorem entropyProduction_gronwall_sigma {c₀ K C₀ Kbar T lam₁ σ : ℝ}
    {Gamma G : ℝ → ℝ → ℝ} {GammaBar0 : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hK : 0 < K) (hKbar : 0 < Kbar)
    (hT : 0 < T) (hlam₁ : 0 < lam₁) (hσ : σ ∈ Ioo 0 2)
    (hGamma_cont : ∀ lam ∈ Ioo 0 lam₁, ContinuousOn (Gamma lam) (Icc 0 T))
    (hG_cont : ∀ lam ∈ Ioo 0 lam₁, ContinuousOn (G lam) (Icc 0 T))
    (hnonneg : ∀ lam ∈ Ioo 0 lam₁, ∀ t ∈ Icc 0 T, 0 ≤ Gamma lam t ∧ 0 ≤ G lam t)
    (hinit : ∀ lam ∈ Ioo 0 lam₁, Gamma lam 0 ≤ C₀ * lam ^ 2 ∧ GammaBar0 lam ≤ Kbar * lam ^ 2)
    (hineq : ∀ lam ∈ Ioo 0 lam₁, ∀ t ∈ Icc 0 T,
      Gamma lam t + c₀ * (∫ s in (0 : ℝ)..t, G lam s) ≤
        K * GammaBar0 lam + K * (Gamma lam t) ^ 2 + K * lam ^ 4 +
          K * (∫ s in (0 : ℝ)..t, Gamma lam s * G lam s) +
          K * (∫ s in (0 : ℝ)..t, (Gamma lam s + (Gamma lam s) ^ 2))) :
    ∃ lam₀ > 0, lam₀ ≤ lam₁ ∧
      ∀ lam ∈ Ioo 0 lam₀, ∀ t ∈ Icc 0 T, Gamma lam t ≤ Kbar * lam ^ (2 - σ) := by
  obtain ⟨C, hC_pos, lam₂, hlam₂_pos, hlam₂_le, hquad⟩ :=
    entropyProduction_gronwall_quadratic hc₀ hK hKbar hT hlam₁
      hGamma_cont hG_cont hnonneg hinit hineq
  let r : ℝ := (Kbar / C) ^ (1 / σ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hKbar hC_pos) _
  let lam₀ : ℝ := min lam₂ r
  have hlam₀_pos : 0 < lam₀ := lt_min hlam₂_pos hr_pos
  have hlam₀_le : lam₀ ≤ lam₁ := (min_le_left _ _).trans hlam₂_le
  refine ⟨lam₀, hlam₀_pos, hlam₀_le, fun lam hlam t ht ↦ ?_⟩
  have hlam_in : lam ∈ Ioo 0 lam₂ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
  have hlam_le_r : lam ≤ r := hlam.2.le.trans (min_le_right _ _)
  have hpow : lam ^ σ ≤ Kbar / C := by
    calc lam ^ σ ≤ r ^ σ := Real.rpow_le_rpow hlam.1.le hlam_le_r hσ.1.le
      _ = (Kbar / C) ^ ((1 / σ) * σ) := (Real.rpow_mul (div_pos hKbar hC_pos).le (1 / σ) σ).symm
      _ = Kbar / C := by rw [one_div_mul_cancel hσ.1.ne', Real.rpow_one]
  have hC_lam : C * lam ^ σ ≤ Kbar := (le_div_iff₀' hC_pos).mp hpow
  have hlam_sq : lam ^ (2 : ℕ) = lam ^ σ * lam ^ (2 - σ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_add hlam.1]
    congr 1
    ring
  calc Gamma lam t ≤ C * lam ^ 2 := hquad lam hlam_in t ht
    _ = (C * lam ^ σ) * lam ^ (2 - σ) := by rw [hlam_sq]; ring
    _ ≤ Kbar * lam ^ (2 - σ) :=
        mul_le_mul_of_nonneg_right hC_lam (Real.rpow_nonneg hlam.1.le _)

end Papers.arxiv_0905_2893
