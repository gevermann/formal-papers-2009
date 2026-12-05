module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Maximum Entropy on
   Compact Groups", arXiv:0901.0015 (2009-03-29 revision), https://arxiv.org/abs/0901.0015, DOI:
   https://doi.org/10.3390/e11020222. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0901_0015.ConvolutionConvergence

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.LConvolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Rate of Convergence (Section 6)

This module formalizes Section 6 (`compgr6.tex:826-968`) of Peter Harremoës, "Maximum Entropy on
Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29 revision): exponential convergence in KL
divergence, exponential convergence in total variation (Kloss's theorem), and `U`-almost-everywhere
pointwise convergence of the Radon–Nikodym densities `d(P^{*n})/dU → 1`.

## Main declarations

- `ae_le_rnDeriv_of_withDensity_le`, `klDiv_mconv_le_one_sub_mul_of_ae_le`,
  `klDiv_mconvPow_le_one_sub_pow_mul`, `toReal_klDiv_mconvPow_le_one_sub_pow_mul`:
  Lemma 22 (`compgr6.tex:831-861`), showing
  `D(P^{*n} ‖ U) ≤ (1 - c)^{n - 1} D(P ‖ U)` when `dP/dU ≥ c > 0`.
- `klDiv_subgroupHaarProbMeasure_le_klDiv`, `ofReal_log_two_le_klDiv_of_closedSubgroup`,
  `hasNonCosetSupport_of_klDiv_lt_log_two`: subgroup lower bound `D(P ‖ U) ≥ log [G : F] ≥ log 2`
  (`compgr6.tex:863-870`).
- `exists_pos_ae_le_rnDeriv_mconv_self_of_klDiv_lt_log_two`: Proposition 23
  (`compgr6.tex:872-911`), showing `D(P ‖ U) < log 2` implies `d(P ∗ P)/dU ≥ c > 0`.
- `exists_lt_one_klDiv_mconvPow_le`, `exists_lt_one_klDiv_mconvPow_le_of_secondCountable`:
  Theorem 24 (`compgr6.tex:916-922`), exponential decay of `D(P^{*n} ‖ U)`.
- `exists_lt_one_tvDist_mconvPow_le`, `exists_lt_one_tvDist_mconvPow_le_of_secondCountable`,
  `tendsto_tvDist_mconvPow_zero`: Corollary 25 (`compgr6.tex:927-942`), exponential decay of
  `tvDist (P^{*n}) U` (Kloss's theorem).
- `ae_tendsto_toReal_rnDeriv_mconvPow_one`, `ae_tendsto_rnDeriv_mconvPow_one`,
  `ae_tendsto_toReal_rnDeriv_mconvPow_one_of_secondCountable`: Corollary 26 (`compgr6.tex:944-968`),
  `U`-a.e. pointwise convergence of `d(P^{*n})/dU → 1` via Borel–Cantelli.

## Source correspondence

- `compgr6.tex:831-861` (Lemma 22): `klDiv_mconv_le_one_sub_mul_of_ae_le`,
  `klDiv_mconvPow_le_one_sub_pow_mul`, `toReal_klDiv_mconvPow_le_one_sub_pow_mul`.
- `compgr6.tex:863-870`: `klDiv_subgroupHaarProbMeasure_le_klDiv`,
  `ofReal_log_two_le_klDiv_of_closedSubgroup`, `hasNonCosetSupport_of_klDiv_lt_log_two`.
- `compgr6.tex:872-911` (Proposition 23): `exists_pos_ae_le_rnDeriv_mconv_self_of_klDiv_lt_log_two`.
- `compgr6.tex:916-922` (Theorem 24): `exists_lt_one_klDiv_mconvPow_le`,
  `exists_lt_one_klDiv_mconvPow_le_of_secondCountable`.
- `compgr6.tex:927-942` (Corollary 25, Kloss's theorem): `exists_lt_one_tvDist_mconvPow_le`,
  `exists_lt_one_tvDist_mconvPow_le_of_secondCountable`, `tendsto_tvDist_mconvPow_zero`.
- `compgr6.tex:944-968` (Corollary 26): `ae_tendsto_toReal_rnDeriv_mconvPow_one`,
  `ae_tendsto_rnDeriv_mconvPow_one`, `ae_tendsto_toReal_rnDeriv_mconvPow_one_of_secondCountable`.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Lower-bounded densities and Lemma 22 (`compgr6.tex:831-861`) -/

section LemmaLower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- If `c • U = U.withDensity (fun _ ↦ ENNReal.ofReal c) ≤ P`, then `ENNReal.ofReal c ≤ dP/dU`
holds `U`-almost everywhere. -/
theorem ae_le_rnDeriv_of_withDensity_le (P : Measure G) [IsFiniteMeasure P] {c : ℝ}
    (hle : (Measure.haarProbMeasure G).withDensity (fun _ ↦ ENNReal.ofReal c) ≤ P) :
    ∀ᵐ g ∂Measure.haarProbMeasure G,
      ENNReal.ofReal c ≤ P.rnDeriv (Measure.haarProbMeasure G) g := by
  let U := Measure.haarProbMeasure G
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ ↦ ?_
  let hsing := Measure.mutuallySingular_singularPart P U
  let S : Set G := hsing.nullSet
  have hS_meas : MeasurableSet S := hsing.measurableSet_nullSet
  have hU_Sc : U Sᶜ = 0 := hsing.measure_compl_nullSet
  have hPs_S : P.singularPart U S = 0 := hsing.measure_nullSet
  have hUs : U (s ∩ S) = U s := by
    rw [← measure_inter_add_sdiff s hS_meas, Set.sdiff_eq,
      measure_mono_null Set.inter_subset_right hU_Sc, add_zero]
  have hwd_eq : ∫⁻ x in s, ENNReal.ofReal c ∂U =
      (U.withDensity (fun _ ↦ ENNReal.ofReal c)) (s ∩ S) := by
    rw [withDensity_apply _ (hs.inter hS_meas), setLIntegral_const, setLIntegral_const, hUs]
  have hP_le : P (s ∩ S) ≤ ∫⁻ x in s, P.rnDeriv U x ∂U := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add P U]
    rw [add_apply, measure_mono_null Set.inter_subset_right hPs_S, zero_add,
      withDensity_apply _ (hs.inter hS_meas)]
    exact lintegral_mono_set Set.inter_subset_left
  exact hwd_eq ▸ (hle (s ∩ S)).trans hP_le

private lemma le_one_of_ae_ofReal_le_rnDeriv (P : Measure G) [IsProbabilityMeasure P] {c : ℝ}
    (hae : ∀ᵐ g ∂Measure.haarProbMeasure G,
      ENNReal.ofReal c ≤ P.rnDeriv (Measure.haarProbMeasure G) g) : c ≤ 1 := by
  let U := Measure.haarProbMeasure G
  have hwd : U.withDensity (fun _ ↦ ENNReal.ofReal c) ≤ U.withDensity (P.rnDeriv U) :=
    withDensity_mono hae
  have hle : ENNReal.ofReal c • U ≤ P := by
    rw [← withDensity_const]
    exact hwd.trans (by
      conv_rhs => rw [Measure.haveLebesgueDecomposition_add P U]
      exact fun s ↦ le_add_self)
  have huniv : ENNReal.ofReal c ≤ 1 := by
    simpa [smul_apply, smul_eq_mul, measure_univ] using hle Set.univ
  exact ENNReal.ofReal_le_one.mp huniv

private lemma eq_haarProbMeasure_of_le (P : Measure G) [IsProbabilityMeasure P]
    (hUP : Measure.haarProbMeasure G ≤ P) : P = Measure.haarProbMeasure G := by
  let U := Measure.haarProbMeasure G
  ext s hs
  refine le_antisymm ?_ (hUP s)
  have hreal : P.real s ≤ U.real s := by
    have h1 : P.real s + P.real sᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hs, probReal_univ]
    have h2 : U.real s + U.real sᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hs, probReal_univ]
    have hs_le : U.real s ≤ P.real s := ENNReal.toReal_mono (measure_ne_top P s) (hUP s)
    have hsc_le : U.real sᶜ ≤ P.real sᶜ := ENNReal.toReal_mono (measure_ne_top P sᶜ) (hUP sᶜ)
    linarith
  have h1 : ENNReal.ofReal (P.real s) ≤ ENNReal.ofReal (U.real s) := ENNReal.ofReal_le_ofReal hreal
  rwa [MeasureTheory.ofReal_measureReal, MeasureTheory.ofReal_measureReal] at h1

/-- One-step KL contraction in Lemma `lower` (`compgr6.tex:851-860`): if `dP/dU ≥ c > 0`
`U`-a.e., then `D(Q ∗ P ‖ U) ≤ (1 - c) * D(Q ‖ U)` for every probability measure `Q`. -/
theorem klDiv_mconv_le_one_sub_mul_of_ae_le [MeasurableMul₂ G] (Q P : Measure G)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    (hae : ∀ᵐ g ∂Measure.haarProbMeasure G,
      ENNReal.ofReal c ≤ P.rnDeriv (Measure.haarProbMeasure G) g) :
    klDiv (Q ∗ₘ P) (Measure.haarProbMeasure G) ≤
      ENNReal.ofReal (1 - c) * klDiv Q (Measure.haarProbMeasure G) := by
  let U := Measure.haarProbMeasure G
  have hc1 : c ≤ 1 := le_one_of_ae_ofReal_le_rnDeriv P hae
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · have hUP : U ≤ P := by
      rw [← one_smul ℝ≥0∞ U, ← ENNReal.ofReal_one, ← withDensity_const]
      refine (withDensity_mono hae).trans ?_
      conv_rhs => rw [Measure.haveLebesgueDecomposition_add P U]
      exact fun s ↦ le_add_self
    have hPU : P = U := eq_haarProbMeasure_of_le P hUP
    rw [hPU, mconv_haarProbMeasure_right, klDiv_self]
    exact bot_le
  · let R : Measure G :=
      P.singularPart U + U.withDensity (fun x ↦ P.rnDeriv U x - ENNReal.ofReal c)
    have hae_add :
        P.rnDeriv U =ᵐ[U] fun x ↦ ENNReal.ofReal c + (P.rnDeriv U x - ENNReal.ofReal c) :=
      hae.mono fun x hx ↦ (add_tsub_cancel_of_le hx).symm
    have hP_decomp : P = ENNReal.ofReal c • U + R := by
      have hf_eq : (fun x ↦ ENNReal.ofReal c + (P.rnDeriv U x - ENNReal.ofReal c)) =
          (fun _ ↦ ENNReal.ofReal c) + (fun x ↦ P.rnDeriv U x - ENNReal.ofReal c) := rfl
      calc P = P.singularPart U + U.withDensity (P.rnDeriv U) :=
            Measure.haveLebesgueDecomposition_add P U
        _ = P.singularPart U + U.withDensity
              ((fun _ ↦ ENNReal.ofReal c) + (fun x ↦ P.rnDeriv U x - ENNReal.ofReal c)) := by
            rw [withDensity_congr_ae hae_add, hf_eq]
        _ = ENNReal.ofReal c • U + R := by
            rw [withDensity_add_left measurable_const _, withDensity_const, add_left_comm]
    have hP_univ : (ENNReal.ofReal c • U + R) Set.univ = 1 := by
      rw [← hP_decomp]
      exact measure_univ (μ := P)
    rw [add_apply, smul_apply, smul_eq_mul, measure_univ (μ := U), mul_one] at hP_univ
    have hR_univ : R Set.univ = ENNReal.ofReal (1 - c) := by
      have h1 : R Set.univ = 1 - ENNReal.ofReal c := by
        calc R Set.univ
            = (ENNReal.ofReal c + R Set.univ) - ENNReal.ofReal c :=
              (ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top).symm
          _ = 1 - ENNReal.ofReal c := by rw [hP_univ]
      rw [h1, ENNReal.ofReal_sub _ hc.le, ENNReal.ofReal_one]
    let a : ℝ≥0 := ⟨1 - c, sub_nonneg.mpr hc1⟩
    let b : ℝ≥0 := ⟨c, hc.le⟩
    have hab : a + b = 1 := NNReal.eq (by change (1 - c) + c = 1; ring)
    have ha_pos : (0 : ℝ≥0) < a := sub_pos.mpr hc_lt
    have ha_ne0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha_pos.ne'
    have ha_eq : (a : ℝ≥0∞) = ENNReal.ofReal (1 - c) := by
      rw [ENNReal.coe_nnreal_eq]; rfl
    have hb_eq : (b : ℝ≥0∞) = ENNReal.ofReal c := by
      rw [ENNReal.coe_nnreal_eq]; rfl
    let S : Measure G := (a : ℝ≥0∞)⁻¹ • R
    have hS_prob : IsProbabilityMeasure S := ⟨by
      rw [smul_apply, smul_eq_mul, hR_univ, ← ha_eq,
        ENNReal.inv_mul_cancel ha_ne0 ENNReal.coe_ne_top]⟩
    have hsmul_coe : ∀ (k : ℝ≥0) (ν : Measure G), k • ν = (k : ℝ≥0∞) • ν := fun k ν ↦ by
      ext s _; simp
    have hP_split_enn : P = (a : ℝ≥0∞) • S + (b : ℝ≥0∞) • U := by
      have haS : (a : ℝ≥0∞) • S = R := by
        dsimp only [S]
        rw [smul_smul, ENNReal.mul_inv_cancel ha_ne0 ENNReal.coe_ne_top, one_smul]
      rw [haS, hb_eq, add_comm]
      exact hP_decomp
    have hQP_split : Q ∗ₘ P = a • (Q ∗ₘ S) + b • (Q ∗ₘ U) := by
      have hS_smul : Q ∗ₘ ((a : ℝ≥0∞) • S) = a • (Q ∗ₘ S) := by
        rw [Measure.mconv_smul_right, ← hsmul_coe a]
      have hU_smul : Q ∗ₘ ((b : ℝ≥0∞) • U) = b • (Q ∗ₘ U) := by
        rw [Measure.mconv_smul_right, ← hsmul_coe b]
      rw [hP_split_enn, Measure.mconv_add, hS_smul, hU_smul]
    calc klDiv (Q ∗ₘ P) U
        = klDiv (a • (Q ∗ₘ S) + b • (Q ∗ₘ U)) U := by rw [hQP_split]
      _ ≤ (a : ℝ≥0∞) * klDiv (Q ∗ₘ S) U + (b : ℝ≥0∞) * klDiv (Q ∗ₘ U) U :=
          TauCeti.klDiv_smul_add_smul_le hab
      _ ≤ (a : ℝ≥0∞) * klDiv Q U + (b : ℝ≥0∞) * klDiv U U := by
          rw [mconv_haarProbMeasure_right]
          gcongr
          exact klDiv_mconv_haarProbMeasure_le_left Q S
      _ = ENNReal.ofReal (1 - c) * klDiv Q U := by
          rw [klDiv_self, mul_zero, add_zero, ha_eq]

/-- **Lemma 22 (`compgr6.tex:831-861`), `n + 1` form**:
if `dP/dU ≥ c > 0` `U`-a.e., then `D(P^{*(n + 1)} ‖ U) ≤ (1 - c)^n * D(P ‖ U)`. -/
theorem klDiv_mconvPow_succ_le_one_sub_pow_mul [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    (hae : ∀ᵐ g ∂Measure.haarProbMeasure G,
      ENNReal.ofReal c ≤ P.rnDeriv (Measure.haarProbMeasure G) g) :
    ∀ n : ℕ, klDiv (mconvPow P (n + 1)) (Measure.haarProbMeasure G) ≤
      ENNReal.ofReal ((1 - c) ^ n) * klDiv P (Measure.haarProbMeasure G)
  | 0 => by simp
  | n + 1 => by
      have hc1 : c ≤ 1 := le_one_of_ae_ofReal_le_rnDeriv P hae
      have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
      have : IsProbabilityMeasure (mconvPow P (n + 1)) := instIsProbabilityMeasureMconvPow P (n + 1)
      have ih := klDiv_mconvPow_succ_le_one_sub_pow_mul P hc hae n
      calc klDiv (mconvPow P (n + 2)) (Measure.haarProbMeasure G)
          = klDiv (mconvPow P (n + 1) ∗ₘ P) (Measure.haarProbMeasure G) := by
            rw [mconvPow_succ_right]
        _ ≤ ENNReal.ofReal (1 - c) * klDiv (mconvPow P (n + 1)) (Measure.haarProbMeasure G) :=
            klDiv_mconv_le_one_sub_mul_of_ae_le (mconvPow P (n + 1)) P hc hae
        _ ≤ ENNReal.ofReal (1 - c) *
              (ENNReal.ofReal ((1 - c) ^ n) * klDiv P (Measure.haarProbMeasure G)) := by
            gcongr
        _ = ENNReal.ofReal ((1 - c) ^ (n + 1)) * klDiv P (Measure.haarProbMeasure G) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul h1c_nn, pow_succ']

/-- **Lemma 22 (`compgr6.tex:831-861`), `1 ≤ n` form**:
if `dP/dU ≥ c > 0` `U`-a.e., then `D(P^{*n} ‖ U) ≤ (1 - c)^{n - 1} * D(P ‖ U)` for all `1 ≤ n`. -/
theorem klDiv_mconvPow_le_one_sub_pow_mul [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    (hae : ∀ᵐ g ∂Measure.haarProbMeasure G,
      ENNReal.ofReal c ≤ P.rnDeriv (Measure.haarProbMeasure G) g)
    {n : ℕ} (hn : 1 ≤ n) :
    klDiv (mconvPow P n) (Measure.haarProbMeasure G) ≤
      ENNReal.ofReal ((1 - c) ^ (n - 1)) * klDiv P (Measure.haarProbMeasure G) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using klDiv_mconvPow_succ_le_one_sub_pow_mul P hc hae k

/-- **Lemma 22 (`compgr6.tex:831-861`), real-valued form**:
when `D(P ‖ U) < ∞` and `dP/dU ≥ c > 0` `U`-a.e.,
`(D(P^{*n} ‖ U)).toReal ≤ (1 - c)^{n - 1} * (D(P ‖ U)).toReal` for all `1 ≤ n`. -/
theorem toReal_klDiv_mconvPow_le_one_sub_pow_mul [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    (hae : ∀ᵐ g ∂Measure.haarProbMeasure G,
      ENNReal.ofReal c ≤ P.rnDeriv (Measure.haarProbMeasure G) g)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) :
    (klDiv (mconvPow P n) (Measure.haarProbMeasure G)).toReal ≤
      (1 - c) ^ (n - 1) * (klDiv P (Measure.haarProbMeasure G)).toReal := by
  have hc1 : c ≤ 1 := le_one_of_ae_ofReal_le_rnDeriv P hae
  have h1c_nn : 0 ≤ (1 - c) ^ (n - 1) := pow_nonneg (sub_nonneg.mpr hc1) _
  have hle := klDiv_mconvPow_le_one_sub_pow_mul P hc hae hn
  have hne : ENNReal.ofReal ((1 - c) ^ (n - 1)) * klDiv P (Measure.haarProbMeasure G) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  calc (klDiv (mconvPow P n) (Measure.haarProbMeasure G)).toReal
      ≤ (ENNReal.ofReal ((1 - c) ^ (n - 1)) * klDiv P (Measure.haarProbMeasure G)).toReal :=
        ENNReal.toReal_mono hne hle
    _ = (1 - c) ^ (n - 1) * (klDiv P (Measure.haarProbMeasure G)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1c_nn]

/-- KL divergence decreases along convolution powers for `k ≤ n`. -/
theorem klDiv_mconvPow_le_of_le [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P]
    {k n : ℕ} (hkn : k ≤ n) :
    klDiv (mconvPow P n) (Measure.haarProbMeasure G) ≤
      klDiv (mconvPow P k) (Measure.haarProbMeasure G) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have : IsProbabilityMeasure (mconvPow P k) := instIsProbabilityMeasureMconvPow P k
  have : IsProbabilityMeasure (mconvPow P m) := instIsProbabilityMeasureMconvPow P m
  rw [mconvPow_add]
  exact klDiv_mconv_haarProbMeasure_le_left (mconvPow P k) (mconvPow P m)

end LemmaLower

/-! ### 2. Subgroup lower bound and `1`-bit density theorem (`compgr6.tex:863-911`) -/

section SubgroupLowerAndOneBit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Subgroup lower bound (`compgr6.tex:863-866`)**: if `P` is supported on a closed subgroup
`F`, then `D(U_F ‖ U) ≤ D(P ‖ U)`. -/
theorem klDiv_subgroupHaarProbMeasure_le_klDiv {P : Measure G} [IsProbabilityMeasure P]
    (F : ClosedSubgroup G) (hPF : P (F : Set G) = 1) :
    klDiv (subgroupHaarProbMeasure F) (Measure.haarProbMeasure G) ≤
      klDiv P (Measure.haarProbMeasure G) := by
  let U := Measure.haarProbMeasure G
  by_cases hfin : (F : Subgroup G).FiniteIndex
  · have hU_eq : U (F : Set G) = ((F : Subgroup G).index : ℝ≥0∞)⁻¹ :=
      haarProbMeasure_closedSubgroup_of_finiteIndex F
    have hm_pos : (0 : ℝ) < ((F : Subgroup G).index : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    have hP_real : P.real (F : Set G) = 1 := by simp [Measure.real_def, hPF]
    have hU_real : U.real (F : Set G) = ((F : Subgroup G).index : ℝ)⁻¹ := by
      simp [Measure.real_def, hU_eq]
    have hU_pos : 0 < U.real (F : Set G) := by rw [hU_real]; exact inv_pos.mpr hm_pos
    have hbd := ofReal_neg_log_measureReal_le_klDiv F.isClosed'.measurableSet hP_real hU_pos
    change ENNReal.ofReal (-Real.log (U.real (F : Set G))) ≤ klDiv P U at hbd
    rw [hU_real, Real.log_inv, neg_neg] at hbd
    rwa [klDiv_subgroupHaarProbMeasure_of_finiteIndex F]
  · have hU0 : U (F : Set G) = 0 := haarProbMeasure_closedSubgroup_eq_zero_of_infiniteIndex F hfin
    have hnot_ac : ¬ P ≪ U := fun hac ↦ one_ne_zero (hPF ▸ hac hU0)
    rw [klDiv_of_not_ac hnot_ac]
    exact le_top

/-- **One-bit subgroup obstruction (`compgr6.tex:863-870`)**: if `P` is supported on a proper
closed subgroup `F ≠ ⊤`, then `log 2 ≤ D(P ‖ U)`. -/
theorem ofReal_log_two_le_klDiv_of_closedSubgroup {P : Measure G} [IsProbabilityMeasure P]
    (F : ClosedSubgroup G) (hF : (F : Subgroup G) ≠ ⊤) (hPF : P (F : Set G) = 1) :
    ENNReal.ofReal (Real.log 2) ≤ klDiv P (Measure.haarProbMeasure G) := by
  by_cases hfin : (F : Subgroup G).FiniteIndex
  · have hidx : 2 ≤ (F : Subgroup G).index := Subgroup.one_lt_index_of_ne_top hF
    have hlog : Real.log 2 ≤ Real.log ((F : Subgroup G).index : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hidx)
    calc ENNReal.ofReal (Real.log 2)
        ≤ ENNReal.ofReal (Real.log ((F : Subgroup G).index : ℝ)) := ENNReal.ofReal_le_ofReal hlog
      _ = klDiv (subgroupHaarProbMeasure F) (Measure.haarProbMeasure G) :=
          (klDiv_subgroupHaarProbMeasure_of_finiteIndex F).symm
      _ ≤ klDiv P (Measure.haarProbMeasure G) := klDiv_subgroupHaarProbMeasure_le_klDiv F hPF
  · have hU0 : Measure.haarProbMeasure G (F : Set G) = 0 :=
      haarProbMeasure_closedSubgroup_eq_zero_of_infiniteIndex F hfin
    have hnot_ac : ¬ P ≪ Measure.haarProbMeasure G := fun hac ↦ one_ne_zero (hPF ▸ hac hU0)
    rw [klDiv_of_not_ac hnot_ac]
    exact le_top

/-- **One-bit non-coset support criterion (`compgr6.tex:869-870`)**: if `P` is regular and
`D(P ‖ U) < log 2`, then `P` cannot be supported in any coset of a proper closed subgroup. -/
theorem hasNonCosetSupport_of_klDiv_lt_log_two {P : Measure G}
    [IsProbabilityMeasure P] [P.Regular]
    (hkl : klDiv P (Measure.haarProbMeasure G) < ENNReal.ofReal (Real.log 2)) :
    HasNonCosetSupport P := by
  rw [hasNonCosetSupport_iff]
  intro F g hF hsub
  let U := Measure.haarProbMeasure G
  have hP_supp : P P.support = 1 := by
    have hc : P P.supportᶜ = 0 := Measure.measure_compl_support_of_regular
    exact (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp hc
  have hP_coset : P (g • (F : Set G)) = 1 := by
    refine le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ) ?_
    exact hP_supp ▸ measure_mono hsub
  let Q : Measure G := P.map (fun x : G ↦ g⁻¹ * x)
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (continuous_const_mul g⁻¹).measurable.aemeasurable).2
      inferInstance
  have hQF : Q (F : Set G) = 1 := by
    dsimp only [Q]
    have hF_meas : MeasurableSet (F : Set G) := F.isClosed'.measurableSet
    rw [Measure.map_apply (continuous_const_mul g⁻¹).measurable hF_meas]
    have hpre : (fun x : G ↦ g⁻¹ * x) ⁻¹' (F : Set G) = g • (F : Set G) := by
      ext x
      exact ⟨fun hx ↦ ⟨g⁻¹ * x, hx, by simp [smul_eq_mul]⟩, by
        rintro ⟨y, hy, rfl⟩
        simpa [smul_eq_mul] using hy⟩
    rw [hpre]
    exact hP_coset
  have hQ_kl : klDiv Q U ≤ klDiv P U := by
    have hU_map : U.map (fun x : G ↦ g⁻¹ * x) = U := MeasureTheory.map_mul_left_eq_self U g⁻¹
    dsimp only [Q]
    conv_lhs => rw [← hU_map]
    exact klDiv_map_le P U (continuous_const_mul g⁻¹).measurable
  have hlow := ofReal_log_two_le_klDiv_of_closedSubgroup F hF hQF
  exact (hlow.trans hQ_kl).not_gt hkl

/-- **Proposition 23 (`compgr6.tex:872-911`)**:
if `D(P ‖ U) < log 2`, then there exists `c > 0` such that `d(P ∗ P)/dU ≥ c` (`U`-a.e. and
equivalently `c • U ≤ P ∗ P`). -/
theorem exists_pos_ae_le_rnDeriv_mconv_self_of_klDiv_lt_log_two [MeasurableMul₂ G]
    (P : Measure G) [IsProbabilityMeasure P]
    (hkl : klDiv P (Measure.haarProbMeasure G) < ENNReal.ofReal (Real.log 2)) :
    ∃ c : ℝ, 0 < c ∧
      (Measure.haarProbMeasure G).withDensity (fun _ ↦ ENNReal.ofReal c) ≤ P ∗ₘ P ∧
      ∀ᵐ y ∂Measure.haarProbMeasure G, ENNReal.ofReal c ≤ (P ∗ₘ P).rnDeriv
        (Measure.haarProbMeasure G) y := by
  let U := Measure.haarProbMeasure G
  have hfin : klDiv P U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl.le
  have hac : P ≪ U := (klDiv_ne_top_iff.mp hfin).1
  let S₀ : Set G := {x : G | 0 < P.rnDeriv U x ∧ P.rnDeriv U x < ⊤}
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv P U)).inter
      (measurableSet_lt (Measure.measurable_rnDeriv P U) measurable_const)
  have hP_S₀c : P S₀ᶜ = 0 := by
    have hZ_meas : MeasurableSet {x : G | P.rnDeriv U x = 0} :=
      (Measure.measurable_rnDeriv P U) (measurableSet_singleton (0 : ℝ≥0∞))
    have hPZ : P {x : G | P.rnDeriv U x = 0} = 0 := by
      have h_eq : P {x : G | P.rnDeriv U x = 0} =
          (U.withDensity (P.rnDeriv U)) {x : G | P.rnDeriv U x = 0} :=
        congrArg (fun ν : Measure G ↦ ν {x : G | P.rnDeriv U x = 0})
          (Measure.withDensity_rnDeriv_eq P U hac).symm
      rw [h_eq, withDensity_apply _ hZ_meas]
      have hcon : ∀ x ∈ {x : G | P.rnDeriv U x = 0}, P.rnDeriv U x = (0 : ℝ≥0∞) := fun _ hx ↦ hx
      rw [setLIntegral_congr_fun hZ_meas hcon]
      simp
    have hPT : P {x : G | P.rnDeriv U x = ⊤} = 0 := by
      have hae : ∀ᵐ x ∂P, P.rnDeriv U x < ⊤ := hac (Measure.rnDeriv_lt_top P U)
      simpa [ae_iff] using hae
    have hsub : S₀ᶜ ⊆ {x : G | P.rnDeriv U x = 0} ∪ {x : G | P.rnDeriv U x = ⊤} := by
      intro x hx
      simp only [S₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt, top_le_iff,
        pos_iff_ne_zero] at hx
      by_cases hx0 : P.rnDeriv U x = 0
      · exact Or.inl hx0
      · exact Or.inr (hx hx0)
    exact measure_mono_null hsub (measure_union_null hPZ hPT)
  have hP_S₀ : P.real S₀ = 1 := by
    have h1 : P S₀ = 1 := (prob_compl_eq_zero_iff hS₀_meas).mp hP_S₀c
    simp [Measure.real_def, h1]
  obtain ⟨hUS₀_pos, hneg_log⟩ :=
    measureReal_pos_and_neg_log_le_toReal_klDiv hS₀_meas hfin hP_S₀
  have htoReal_lt : (klDiv P U).toReal < Real.log 2 := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le] at hlt
  have hhalf_lt : (1 / 2 : ℝ) < U.real S₀ := by
    have hlog_lt : Real.log (1 / 2 : ℝ) < Real.log (U.real S₀) := by
      rw [one_div, Real.log_inv]
      linarith
    exact (Real.log_lt_log_iff (by norm_num) hUS₀_pos).mp hlog_lt
  let A : ℕ → Set G := fun k ↦ {x : G | ENNReal.ofReal (1 / ((k : ℝ) + 1)) < P.rnDeriv U x}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv P U)
  have hA_mono : Monotone A := fun k₁ k₂ hk x hx ↦ by
    have hle : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (ENNReal.ofReal_le_ofReal hle).trans_lt hx
  have hS₀_sub : S₀ ⊆ ⋃ k : ℕ, A k := fun x ⟨hx0, hxtop⟩ ↦ by
    have hpos : 0 < (P.rnDeriv U x).toReal := ENNReal.toReal_pos hx0.ne' hxtop.ne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change ENNReal.ofReal (1 / ((k : ℝ) + 1)) < P.rnDeriv U x
    rw [← ENNReal.ofReal_toReal hxtop.ne]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr hk
  have hU_union_gt : (1 / 2 : ℝ) < U.real (⋃ k : ℕ, A k) :=
    hhalf_lt.trans_le (ENNReal.toReal_mono (measure_ne_top U _) (measure_mono hS₀_sub))
  have hU_lim : Tendsto (fun k : ℕ ↦ U.real (A k)) atTop (𝓝 (U.real (⋃ k : ℕ, A k))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := U) hA_mono
    exact (ENNReal.continuousAt_toReal (measure_ne_top U _)).tendsto.comp h1
  obtain ⟨k, hk⟩ := (hU_lim.eventually (lt_mem_nhds hU_union_gt)).exists
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let E : Set G := A k
  have hE_meas : MeasurableSet E := hA_meas k
  have hUE_gt : (1 / 2 : ℝ) < U.real E := hk
  let c : ℝ := ε ^ 2 * (2 * (U.real E - 1 / 2))
  have hc_pos : 0 < c := by positivity
  have hconv_eq : P ∗ₘ P = U.withDensity (P.rnDeriv U ⋆ₘₗ[U] P.rnDeriv U) :=
    MeasureTheory.mconv_eq_withDensity_mlconvolution_rnDeriv hac hac
  have hpt : ∀ y : G, ENNReal.ofReal c ≤ (P.rnDeriv U ⋆ₘₗ[U] P.rnDeriv U) y := fun y ↦ by
    let T : G → G := fun x ↦ x⁻¹ * y
    have hT_meas : Measurable T := continuous_inv.measurable.mul_const y
    have hT_mp : MeasurePreserving T U U := by
      have hcomp : T = Inv.inv ∘ (y⁻¹ * ·) := funext fun x ↦ by simp [T]
      rw [hcomp]
      exact (Measure.measurePreserving_inv U).comp (measurePreserving_mul_left U y⁻¹)
    let Ey : Set G := T ⁻¹' E
    have hEy_meas : MeasurableSet Ey := hE_meas.preimage hT_meas
    have hUEy : U.real Ey = U.real E := by
      simp [Measure.real_def, Ey, hT_mp.measure_preimage hE_meas.nullMeasurableSet]
    have h_union_inter : U (E ∪ Ey) + U (E ∩ Ey) = U E + U Ey :=
      measure_union_add_inter E hEy_meas
    have h_union_inter_real : U.real (E ∪ Ey) + U.real (E ∩ Ey) = U.real E + U.real Ey := by
      have := congrArg ENNReal.toReal h_union_inter
      simpa only [ENNReal.toReal_add (measure_ne_top U _) (measure_ne_top U _),
        Measure.real_def] using this
    have h_union_le : U.real (E ∪ Ey) ≤ 1 := by simp
    have h_inter_real : 2 * (U.real E - 1 / 2) ≤ U.real (E ∩ Ey) := by linarith
    calc ENNReal.ofReal c
        = ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (2 * (U.real E - 1 / 2)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg ε)]
      _ ≤ ENNReal.ofReal (ε ^ 2) * U (E ∩ Ey) := by
          gcongr
          rw [← MeasureTheory.ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal h_inter_real
      _ = ∫⁻ _ in E ∩ Ey, ENNReal.ofReal (ε ^ 2) ∂U := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in E ∩ Ey, P.rnDeriv U x * P.rnDeriv U (x⁻¹ * y) ∂U := by
          refine setLIntegral_mono' (hE_meas.inter hEy_meas) fun x ⟨hx1, hx2⟩ ↦ ?_
          rw [sq, ENNReal.ofReal_mul hε_pos.le]
          have h1 : ENNReal.ofReal ε ≤ P.rnDeriv U x := hx1.le
          have h2 : ENNReal.ofReal ε ≤ P.rnDeriv U (x⁻¹ * y) := hx2.le
          exact mul_le_mul' h1 h2
      _ ≤ ∫⁻ x, P.rnDeriv U x * P.rnDeriv U (x⁻¹ * y) ∂U := by
          conv_rhs => rw [← setLIntegral_univ]
          exact lintegral_mono_set (Set.subset_univ _)
      _ = (P.rnDeriv U ⋆ₘₗ[U] P.rnDeriv U) y := (MeasureTheory.mlconvolution_def).symm
  refine ⟨c, hc_pos, ?_, ?_⟩
  · rw [hconv_eq]
    exact withDensity_mono (Eventually.of_forall hpt)
  · have hmeas_ml : Measurable (P.rnDeriv U ⋆ₘₗ[U] P.rnDeriv U) :=
      measurable_mlconvolution U (Measure.measurable_rnDeriv P U) (Measure.measurable_rnDeriv P U)
    have hrn := hconv_eq ▸ Measure.rnDeriv_withDensity U hmeas_ml
    exact hrn.mono fun y hy ↦ hy ▸ hpt y

end SubgroupLowerAndOneBit

/-! ### 3. Exponential KL/TV convergence and density convergence (`compgr6.tex:916-968`) -/

section ExponentialConvergence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Section 6 Main Theorem (`compgr6.tex:916-922`)**: if `P` has non-coset support and
`D(P ‖ U) < ∞`, then `D(P^{*n} ‖ U)` converges to `0` at an exponential rate. -/
theorem exists_lt_one_klDiv_mconvPow_le [MeasurableMul₂ G] {P : Measure G}
    [IsProbabilityMeasure P] [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ {n : ℕ}, 1 ≤ n →
      klDiv (mconvPow P n) (Measure.haarProbMeasure G) ≤ ENNReal.ofReal (C * r ^ n) ∧
      (klDiv (mconvPow P n) (Measure.haarProbMeasure G)).toReal ≤ C * r ^ n := by
  let U := Measure.haarProbMeasure G
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hkl_lim := tendsto_klDiv_mconvPow_zero hsupp hfin
  obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp hkl_lim
    (ENNReal.ofReal (Real.log 2 / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  let N : ℕ := max N₀ 1
  have hN_pos : 1 ≤ N := le_max_right _ _
  have hN_lt : klDiv (mconvPow P N) U < ENNReal.ofReal (Real.log 2) := by
    calc klDiv (mconvPow P N) U
        ≤ ENNReal.ofReal (Real.log 2 / 2) := hN₀ N (le_max_left _ _)
      _ < ENNReal.ofReal (Real.log 2) :=
          (ENNReal.ofReal_lt_ofReal_iff hlog2_pos).mpr (by linarith)
  have : IsProbabilityMeasure (mconvPow P N) := instIsProbabilityMeasureMconvPow P N
  obtain ⟨c₀, hc₀_pos, -, hae₀⟩ :=
    exists_pos_ae_le_rnDeriv_mconv_self_of_klDiv_lt_log_two (mconvPow P N) hN_lt
  let c : ℝ := min c₀ (1 / 2)
  have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le_half : c ≤ 1 / 2 := min_le_right _ _
  have hc_lt_one : c < 1 := by linarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have h1c_lt : 1 - c < 1 := by linarith
  let m : ℕ := 2 * N
  have hm_pos : 0 < m := by omega
  have hm_eq : mconvPow P m = mconvPow P N ∗ₘ mconvPow P N := by
    dsimp [m]; rw [two_mul, mconvPow_add]
  have hae : ∀ᵐ y ∂U, ENNReal.ofReal c ≤ (mconvPow P m).rnDeriv U y := by
    filter_upwards [hae₀] with y hy
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hm_eq ▸ hy)
  let r : ℝ := (1 - c) ^ (1 / (m : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos h1c_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one h1c_pos.le h1c_lt (by positivity)
  have hr_pow_m : r ^ m = 1 - c := by
    rw [← Real.rpow_natCast r m]
    dsimp [r]
    rw [← Real.rpow_mul h1c_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  let Rm : ℝ := (klDiv (mconvPow P m) U).toReal
  let R1 : ℝ := (klDiv P U).toReal
  let C : ℝ := max ((r ^ (2 * m - 1))⁻¹ * Rm) ((r ^ m)⁻¹ * R1) + 1
  have hC_pos : 0 < C := by
    have hrm_nn : 0 ≤ (r ^ (2 * m - 1))⁻¹ * Rm := mul_nonneg (by positivity) ENNReal.toReal_nonneg
    linarith [le_max_left ((r ^ (2 * m - 1))⁻¹ * Rm) ((r ^ m)⁻¹ * R1)]
  refine ⟨C, r, hC_pos, hr_pos, hr_lt, fun {n} hn1 ↦ ?_⟩
  have hfin_n : klDiv (mconvPow P n) U ≠ ⊤ := by
    have hle := klDiv_mconvPow_le_of_le P hn1
    rw [mconvPow_one] at hle
    exact (hle.trans_lt hfin.lt_top).ne
  have hfin_m : klDiv (mconvPow P m) U ≠ ⊤ := by
    have hle := klDiv_mconvPow_le_of_le P (by omega : 1 ≤ m)
    rw [mconvPow_one] at hle
    exact (hle.trans_lt hfin.lt_top).ne
  have htoReal : (klDiv (mconvPow P n) U).toReal ≤ C * r ^ n := by
    by_cases hnm : n < m
    · have hle_P : (klDiv (mconvPow P n) U).toReal ≤ R1 := by
        refine ENNReal.toReal_mono hfin ?_
        simpa [mconvPow_one] using klDiv_mconvPow_le_of_le P hn1
      have hr_pow_le : r ^ m ≤ r ^ n := pow_le_pow_of_le_one hr_pos.le hr_lt.le hnm.le
      have hr_m_pos : 0 < r ^ m := pow_pos hr_pos m
      have hC_ge : (r ^ m)⁻¹ * R1 ≤ C := by
        linarith [le_max_right ((r ^ (2 * m - 1))⁻¹ * Rm) ((r ^ m)⁻¹ * R1)]
      calc (klDiv (mconvPow P n) U).toReal
          ≤ R1 := hle_P
        _ = ((r ^ m)⁻¹ * R1) * r ^ m := by
            rw [mul_assoc, mul_comm R1 (r ^ m), ← mul_assoc, inv_mul_cancel₀ hr_m_pos.ne', one_mul]
        _ ≤ C * r ^ n := by
            exact mul_le_mul hC_ge hr_pow_le (pow_nonneg hr_pos.le m) (by positivity)
    · have hmn : m ≤ n := not_lt.mp hnm
      let k : ℕ := n / m
      let s : ℕ := n % m
      have hk_pos : 1 ≤ k := Nat.div_pos hmn hm_pos
      have hks : k * m + s = n := Nat.div_add_mod' n m
      have hkm_pos : 1 ≤ k * m := Nat.mul_pos hk_pos hm_pos
      have hle_km : klDiv (mconvPow P n) U ≤ klDiv (mconvPow P (k * m)) U := by
        simpa [hks] using klDiv_mconvPow_le_of_le P (by omega : k * m ≤ k * m + s)
      have hfin_km : klDiv (mconvPow P (k * m)) U ≠ ⊤ := by
        have hle := klDiv_mconvPow_le_of_le P hkm_pos
        rw [mconvPow_one] at hle
        exact (hle.trans_lt hfin.lt_top).ne
      have hle_km_real : (klDiv (mconvPow P n) U).toReal ≤ (klDiv (mconvPow P (k * m)) U).toReal :=
        ENNReal.toReal_mono hfin_km hle_km
      have hpow_mul : ∀ j : ℕ, mconvPow P (j * m) = mconvPow (mconvPow P m) j := by
        intro j
        induction j with
        | zero => simp [mconvPow_zero]
        | succ j ih => rw [Nat.succ_mul, mconvPow_add, ih, mconvPow_succ_right]
      have : IsProbabilityMeasure (mconvPow P m) := instIsProbabilityMeasureMconvPow P m
      have hlow := toReal_klDiv_mconvPow_le_one_sub_pow_mul (mconvPow P m) hc_pos hae hfin_m hk_pos
      rw [← hpow_mul k] at hlow
      have h1c_pow : (1 - c) ^ (k - 1) = r ^ (m * (k - 1)) := by
        rw [← hr_pow_m, ← pow_mul, mul_comm m (k - 1)]
      have h_exp_le : n ≤ m * (k - 1) + (2 * m - 1) := by
        have hs_lt : s < m := Nat.mod_lt n hm_pos
        have hkm_eq : m * k = m * (k - 1) + m := by
          calc m * k = m * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk_pos]
            _ = m * (k - 1) + m := by ring
        rw [← hks, mul_comm k m, hkm_eq]
        omega
      have hr_pow_cmp : r ^ (m * (k - 1) + (2 * m - 1)) ≤ r ^ n :=
        pow_le_pow_of_le_one hr_pos.le hr_lt.le h_exp_le
      have hr_2m_pos : 0 < r ^ (2 * m - 1) := pow_pos hr_pos _
      have h_pow_rel : (1 - c) ^ (k - 1) ≤ (r ^ (2 * m - 1))⁻¹ * r ^ n := by
        rw [h1c_pow]
        calc r ^ (m * (k - 1))
            = (r ^ (2 * m - 1))⁻¹ * (r ^ (m * (k - 1)) * r ^ (2 * m - 1)) := by
              rw [mul_left_comm, inv_mul_cancel₀ hr_2m_pos.ne', mul_one]
          _ = (r ^ (2 * m - 1))⁻¹ * r ^ (m * (k - 1) + (2 * m - 1)) := by rw [pow_add]
          _ ≤ (r ^ (2 * m - 1))⁻¹ * r ^ n := by gcongr
      have hC_ge : (r ^ (2 * m - 1))⁻¹ * Rm ≤ C := by
        linarith [le_max_left ((r ^ (2 * m - 1))⁻¹ * Rm) ((r ^ m)⁻¹ * R1)]
      calc (klDiv (mconvPow P n) U).toReal
          ≤ (klDiv (mconvPow P (k * m)) U).toReal := hle_km_real
        _ ≤ (1 - c) ^ (k - 1) * Rm := hlow
        _ ≤ ((r ^ (2 * m - 1))⁻¹ * r ^ n) * Rm :=
            mul_le_mul_of_nonneg_right h_pow_rel ENNReal.toReal_nonneg
        _ = ((r ^ (2 * m - 1))⁻¹ * Rm) * r ^ n := by ring
        _ ≤ C * r ^ n := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hr_pos.le n)
  exact ⟨by rw [← ENNReal.ofReal_toReal hfin_n]; exact ENNReal.ofReal_le_ofReal htoReal, htoReal⟩

/-- Second-countable variant of the Section 6 main theorem (`compgr6.tex:916-922`). -/
theorem exists_lt_one_klDiv_mconvPow_le_of_secondCountable {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure H}
    [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure H) ≠ ⊤) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ {n : ℕ}, 1 ≤ n →
      klDiv (mconvPow P n) (Measure.haarProbMeasure H) ≤ ENNReal.ofReal (C * r ^ n) ∧
      (klDiv (mconvPow P n) (Measure.haarProbMeasure H)).toReal ≤ C * r ^ n := by
  have : MeasurableMul₂ H := ContinuousMul.measurableMul₂
  have : P.Regular := inferInstance
  exact exists_lt_one_klDiv_mconvPow_le hsupp hfin

/-- **Kloss's Total Variation Corollary (`compgr6.tex:927-942`)**: if `P` has non-coset support
and `D(P ‖ U) < ∞`, then `tvDist (P^{*n}) U` converges to `0` at an exponential rate for all
`n : ℕ`. -/
theorem exists_lt_one_tvDist_mconvPow_le [MeasurableMul₂ G] {P : Measure G}
    [IsProbabilityMeasure P] [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, tvDist (mconvPow P n) (Measure.haarProbMeasure G) ≤ C * r ^ n := by
  let U := Measure.haarProbMeasure G
  obtain ⟨C₀, r₀, hC₀_pos, hr₀_pos, hr₀_lt, hkl⟩ :=
    exists_lt_one_klDiv_mconvPow_le hsupp hfin
  let r : ℝ := Real.sqrt r₀
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr₀_pos
  have hr_lt : r < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hr₀_lt)
  let C : ℝ := max (Real.sqrt (2 * C₀)) 2
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, r, hC_pos, hr_pos, hr_lt, fun n ↦ ?_⟩
  have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
  cases n with
  | zero =>
      calc tvDist (mconvPow P 0) U
          ≤ (mconvPow P 0).real Set.univ + U.real Set.univ := tvDist_le_add
        _ = 2 := by simp [probReal_univ]; norm_num
        _ ≤ C := le_max_right _ _
        _ = C * r ^ 0 := by simp
  | succ k =>
      obtain ⟨hkl_le, -⟩ := hkl (Nat.succ_pos k)
      have hetv_sq : etvDist (mconvPow P (k + 1)) U ^ 2 ≤ 2 * klDiv (mconvPow P (k + 1)) U :=
        TauCeti.etvDist_sq_le_two_mul_klDiv
      have hr_sq : r ^ 2 = r₀ := Real.sq_sqrt hr₀_pos.le
      have htv_sq : tvDist (mconvPow P (k + 1)) U ^ 2 ≤ 2 * (C₀ * r₀ ^ (k + 1)) := by
        have hne_rhs : 2 * ENNReal.ofReal (C₀ * r₀ ^ (k + 1)) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
        have hle1 : etvDist (mconvPow P (k + 1)) U ^ 2 ≤
            2 * ENNReal.ofReal (C₀ * r₀ ^ (k + 1)) := hetv_sq.trans (by gcongr)
        have hle2 := ENNReal.toReal_mono hne_rhs hle1
        rw [ENNReal.toReal_pow, ← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ENNReal.toReal_ofReal (by positivity)] at hle2
        exact hle2
      have htv : tvDist (mconvPow P (k + 1)) U ≤ Real.sqrt (2 * C₀) * r ^ (k + 1) := by
        calc tvDist (mconvPow P (k + 1)) U
            = Real.sqrt (tvDist (mconvPow P (k + 1)) U ^ 2) :=
              (Real.sqrt_sq tvDist_nonneg).symm
          _ ≤ Real.sqrt (2 * (C₀ * r₀ ^ (k + 1))) := Real.sqrt_le_sqrt htv_sq
          _ = Real.sqrt (2 * C₀) * r ^ (k + 1) := by
              rw [show 2 * (C₀ * r₀ ^ (k + 1)) = (2 * C₀) * (r ^ 2) ^ (k + 1) by
                  rw [hr_sq]; ring,
                Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2 (k + 1), pow_mul,
                Real.sqrt_sq (by positivity)]
      exact htv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Second-countable variant of Kloss's total variation corollary (`compgr6.tex:927-942`). -/
theorem exists_lt_one_tvDist_mconvPow_le_of_secondCountable {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure H}
    [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure H) ≠ ⊤) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, tvDist (mconvPow P n) (Measure.haarProbMeasure H) ≤ C * r ^ n := by
  have : MeasurableMul₂ H := ContinuousMul.measurableMul₂
  have : P.Regular := inferInstance
  exact exists_lt_one_tvDist_mconvPow_le hsupp hfin

/-- Total-variation convergence `tvDist (P^{*n}) U → 0` (`compgr6.tex:927-942`). -/
theorem tendsto_tvDist_mconvPow_zero [MeasurableMul₂ G] {P : Measure G} [IsProbabilityMeasure P]
    [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ tvDist (mconvPow P n) (Measure.haarProbMeasure G)) atTop (𝓝 0) := by
  obtain ⟨C, r, hC_pos, hr_pos, hr_lt, htv⟩ := exists_lt_one_tvDist_mconvPow_le hsupp hfin
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ tvDist_nonneg) htv

/-- **Pointwise a.e. density convergence (`compgr6.tex:944-968`)**: if `P` has non-coset support
and `D(P ‖ U) < ∞`, then `((P^{*n}).rnDeriv U x).toReal → 1` for `U`-almost every `x : G`. -/
theorem ae_tendsto_toReal_rnDeriv_mconvPow_one [MeasurableMul₂ G] {P : Measure G}
    [IsProbabilityMeasure P] [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    ∀ᵐ x ∂Measure.haarProbMeasure G,
      Tendsto (fun n : ℕ ↦ ((mconvPow P n).rnDeriv (Measure.haarProbMeasure G) x).toReal)
        atTop (𝓝 1) := by
  let U := Measure.haarProbMeasure G
  have hac : P ≪ U := (klDiv_ne_top_iff.mp hfin).1
  obtain ⟨C, r, hC_pos, hr_pos, hr_lt, htv⟩ := exists_lt_one_tvDist_mconvPow_le hsupp hfin
  let B : ℕ → ℕ → Set G := fun k n ↦
    {x : G | (1 : ℝ) / ((k : ℝ) + 1) ≤ |((mconvPow P n).rnDeriv U x).toReal - 1|}
  have hsum_ne_top : ∀ k : ℕ, (∑' n : ℕ, U (B k n)) ≠ ⊤ := fun k ↦ by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    let M : ℝ := max 1 (C / ε)
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hterm : ∀ n : ℕ, U (B k n) ≤ ENNReal.ofReal (M * r ^ n) := fun n ↦ by
      cases n with
      | zero =>
          calc U (B k 0) ≤ U Set.univ := measure_mono (Set.subset_univ _)
            _ = ENNReal.ofReal 1 := by simp
            _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_left _ _)
            _ = ENNReal.ofReal (M * r ^ 0) := by simp
      | succ m =>
          have : IsProbabilityMeasure (mconvPow P m) := instIsProbabilityMeasureMconvPow P m
          have hac_n : mconvPow P (m + 1) ≪ U := by
            rw [mconvPow_succ_right]
            exact Measure.mconv_absolutelyContinuous hac
          have htv_eq : tvDist (mconvPow P (m + 1)) U =
              ∫ x, |1 - ((mconvPow P (m + 1)).rnDeriv U x).toReal| ∂U :=
            tvDist_eq_integral_abs_rnDeriv_of_ac hac_n
          let g : G → ℝ := fun x ↦ |1 - ((mconvPow P (m + 1)).rnDeriv U x).toReal|
          have hg_nn : 0 ≤ᵐ[U] g := ae_of_all _ fun _ ↦ abs_nonneg _
          have hg_int : Integrable g U :=
            ((integrable_const 1).sub Measure.integrable_toReal_rnDeriv).abs
          have hmarkov : ε * U.real (B k (m + 1)) ≤ ∫ x, g x ∂U := by
            have hset : B k (m + 1) = {x : G | ε ≤ g x} := by
              ext x
              simp only [B, g, ε, Set.mem_ofPred_eq, abs_sub_comm]
            rw [hset]
            exact mul_meas_ge_le_integral_of_nonneg hg_nn hg_int ε
          have hU_real : U.real (B k (m + 1)) ≤ M * r ^ (m + 1) := by
            have h1 : ε * U.real (B k (m + 1)) ≤ C * r ^ (m + 1) :=
              hmarkov.trans (htv_eq ▸ htv (m + 1))
            have h2 : U.real (B k (m + 1)) ≤ (C / ε) * r ^ (m + 1) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos, mul_comm _ ε]
              exact h1
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          have h_enn := ENNReal.ofReal_le_ofReal hU_real
          rwa [MeasureTheory.ofReal_measureReal] at h_enn
    have hsum_real : Summable fun n : ℕ ↦ M * r ^ n :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left M
    have hsum_enn : (∑' n : ℕ, U (B k n)) ≤ ENNReal.ofReal (∑' n : ℕ, M * r ^ n) := by
      calc (∑' n : ℕ, U (B k n))
          ≤ ∑' n : ℕ, ENNReal.ofReal (M * r ^ n) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' n : ℕ, M * r ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real).symm
    exact (hsum_enn.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ x ∂U, ∀ k : ℕ, ∀ᶠ n in atTop, x ∉ B k n :=
    ae_all_iff.mpr fun k ↦ ae_eventually_notMem (hsum_ne_top k)
  filter_upwards [hae] with x hx
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx k)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnot_B : ¬ ((1 : ℝ) / ((k : ℝ) + 1) ≤ |((mconvPow P n).rnDeriv U x).toReal - 1|) := hN n hn
  rw [Real.dist_eq]
  exact (not_le.mp hnot_B).trans hk

/-- `ℝ≥0∞`-valued `U`-a.e. pointwise density convergence `d(P^{*n})/dU → 1`
(`compgr6.tex:944-968`). -/
theorem ae_tendsto_rnDeriv_mconvPow_one [MeasurableMul₂ G] {P : Measure G}
    [IsProbabilityMeasure P] [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    ∀ᵐ x ∂Measure.haarProbMeasure G,
      Tendsto (fun n : ℕ ↦ (mconvPow P n).rnDeriv (Measure.haarProbMeasure G) x) atTop (𝓝 1) := by
  let U := Measure.haarProbMeasure G
  have hfin_all : ∀ᵐ x ∂U, ∀ n : ℕ, (mconvPow P n).rnDeriv U x < ⊤ :=
    ae_all_iff.mpr fun n ↦ Measure.rnDeriv_lt_top (mconvPow P n) U
  filter_upwards [ae_tendsto_toReal_rnDeriv_mconvPow_one hsupp hfin, hfin_all] with x hx hxfin
  have hof := (ENNReal.tendsto_ofReal hx).congr fun n ↦ ENNReal.ofReal_toReal (hxfin n).ne
  simpa using hof

/-- Second-countable variant of `U`-a.e. pointwise density convergence (`compgr6.tex:944-968`). -/
theorem ae_tendsto_toReal_rnDeriv_mconvPow_one_of_secondCountable {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure H}
    [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure H) ≠ ⊤) :
    ∀ᵐ x ∂Measure.haarProbMeasure H,
      Tendsto (fun n : ℕ ↦ ((mconvPow P n).rnDeriv (Measure.haarProbMeasure H) x).toReal)
        atTop (𝓝 1) := by
  have : MeasurableMul₂ H := ContinuousMul.measurableMul₂
  have : P.Regular := inferInstance
  exact ae_tendsto_toReal_rnDeriv_mconvPow_one hsupp hfin

end ExponentialConvergence

end Papers.arxiv_0901_0015
