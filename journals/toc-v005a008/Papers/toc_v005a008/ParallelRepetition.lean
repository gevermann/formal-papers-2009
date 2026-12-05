module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Holenstein, "Parallel Repetition:
   Simplifications and the No-Signaling Case", toc-v005a008, DOI:
   https://doi.org/10.4086/toc.2009.v005a008. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v005a008.Defs
public import Papers.toc_v005a008.Preliminaries
public import CslibFrontier.Computability.PCP.ParallelRepetition
import CslibFrontier.Computability.PCP.ParallelRepetition.CoordinateModel
import CslibFrontier.Computability.PCP.ParallelRepetition.Embedding
import CslibFrontier.Computability.PCP.ParallelRepetition.Factorization
import CslibFrontier.Probability.CorrelatedSampling.Embeddability
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Embeddings for Games and the Parallel Repetition Theorem

Formalizes Sections 6 and 7 and Theorem 2.5 of Thomas Holenstein's *Parallel Repetition:
Simplifications and the No-Signaling Case* (Theory of Computing, 2009;
`doi:10.4086/toc.2009.v005a008`).

## Main results

* `lemma_6_4`, `lemma_6_4_suffix`: embedding `(X, Y)` into the conditioned parallel-repetition
  questions with exact constant `15` and base-2 logarithms (Lemma 6.4, Equation (6.2)).
* `lemma_6_5`, `lemma_6_5_tuple`: coordinate-selection step bounding
  `Pr[W_{i_{m+1}} | W_{i_1} ∧ ⋯ ∧ W_{i_m}]` with exact constant `15` (Lemma 6.5,
  Equation (6.20)).
* `lemma_7_1`: the exact recursion bound `p_n ≤ (1 - (1 - v)³ / (26 c))^{n / ℓ}` for
  `0 < v < 1`, `c ≥ 12`, `ℓ ≥ 1` (Lemma 7.1, Equation (7.2)), accounting for integer rounding.
* `theorem_2_5`, `theorem_2_5_strategy`, `theorem_2_5_of_value_le`: the Parallel Repetition
  Theorem (Theorem 2.5), recalling `Cslib.PCP.TwoProverGame.value_pow_le`.
-/

public section

namespace Papers.toc_v005a008

open Finset
open Cslib.PCP
open Cslib.PCP.ParallelRepetition
open Cslib.Probability.CorrelatedSampling (condX condY withKernel)
open scoped Cslib.Probability.PMF

/-! ### Section 6: Embeddings for Games (Lemmas 6.4 and 6.5) -/

/-- Helper: `Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ)` for every natural number `m`. -/
private theorem log_natCast_le_logb_two (m : ℕ) :
    Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.logb]
  · exact log_le_logb_two (by exact_mod_cast hm)

/-- **Lemma 6.4** (arbitrary conditioned coordinate set `C`, exact constant `15`, base-2
logarithms): for a game `G`, strategy `(ha, hb)` for `G^n`, and `C : Finset (Fin n)` with
positive winning probability, there exist `ε_j ≥ 0` for `j ∉ C` such that `(X, Y)` is
`(1 - ε_j)`-embeddable into `(X̃^n, Ỹ^n)` at coordinate `j` and
`∑_{j ∉ C} ε_j ≤ 15 √(#Cᶜ) √(#C · log₂(|A| |B|) + log₂(1 / Pr[W_C]))`. -/
theorem lemma_6_4 {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) {n : ℕ}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) {C : Finset (Fin n)}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∃ ε : {i // i ∉ C} → ℝ,
      (∀ j, 0 ≤ ε j) ∧
      (∀ j, IsEmbeddable G.questions
        (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map
          fun (x, y) ↦ ((x j, y j), (x, y)))
        (ε j)) ∧
      ∑ j, ε j ≤ 15 * Real.sqrt (#Cᶜ) *
        Real.sqrt (#C * Real.logb 2 (Fintype.card A * Fintype.card B) +
          Real.logb 2 (1 / G.winProbOn ha hb C)) := by
  set J : ∀ j : {i // i ∉ C}, PMF ((X × Y) × Shared X Y A B C j) := fun j ↦
    (condLaw G C ha hb hC).map fun ω ↦ (ω.2 j, shared ha hb j ω)
  set ε : {i // i ∉ C} → ℝ := fun j ↦
    3 * dist (J j) (withKernel G.questions fun xy ↦ condX (J j) xy.1) +
      2 * dist (J j) (withKernel G.questions fun xy ↦ condY (J j) xy.2)
  refine ⟨ε, fun j ↦ by positivity, fun j ↦ ?_, ?_⟩
  · have h1 := corollary_5_3 (J j) G.questions le_rfl le_rfl
    rw [PMF.map_comp] at h1
    exact isEmbeddable_filter_questions_of_shared j hC h1
  · have hX := sum_dist_condLaw_withKernel_condX_le (G := G) (ha := ha) (hb := hb) hC
    have hY := sum_dist_condLaw_withKernel_condY_le (G := G) (ha := ha) (hb := hb) hC
    have hsum_nat : ∑ j, ε j ≤ 15 *
        Real.sqrt (#Cᶜ * (#C * Real.log (Fintype.card A * Fintype.card B) +
          Real.log (1 / G.winProbOn ha hb C)) / 2) := by
      simp only [ε, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hp0 : 0 < G.winProbOn ha hb C :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hC
    have hp1 : G.winProbOn ha hb C ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    have hlogp : Real.log (1 / G.winProbOn ha hb C) ≤ Real.logb 2 (1 / G.winProbOn ha hb C) :=
      log_le_logb_two ((one_le_div hp0).mpr hp1)
    have hlogAB : Real.log (Fintype.card A * Fintype.card B : ℝ) ≤
        Real.logb 2 (Fintype.card A * Fintype.card B : ℝ) := by
      simpa only [Nat.cast_mul] using log_natCast_le_logb_two (Fintype.card A * Fintype.card B)
    have hnn_term : 0 ≤ #C * Real.log (Fintype.card A * Fintype.card B) +
        Real.log (1 / G.winProbOn ha hb C) := by
      have h1 : 0 ≤ Real.log (Fintype.card A * Fintype.card B : ℝ) := by
        simpa only [Nat.cast_mul] using Real.log_natCast_nonneg (Fintype.card A * Fintype.card B)
      have h2 : 0 ≤ Real.log (1 / G.winProbOn ha hb C) :=
        Real.log_nonneg ((one_le_div hp0).mpr hp1)
      positivity
    refine hsum_nat.trans ?_
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    calc (#Cᶜ : ℝ) * (#C * Real.log (Fintype.card A * Fintype.card B) +
            Real.log (1 / G.winProbOn ha hb C)) / 2
        ≤ (#Cᶜ : ℝ) * (#C * Real.log (Fintype.card A * Fintype.card B) +
            Real.log (1 / G.winProbOn ha hb C)) :=
          half_le_self (mul_nonneg (Nat.cast_nonneg _) hnn_term)
      _ ≤ (#Cᶜ : ℝ) * (#C * Real.logb 2 (Fintype.card A * Fintype.card B) +
            Real.logb 2 (1 / G.winProbOn ha hb C)) := by
          gcongr

/-- **Lemma 6.4 (Equation (6.2), suffix indexing)**: specializing `lemma_6_4` to the last
`n - k` coordinates `C = {i : Fin n | k ≤ i.val}`, where `#Cᶜ = k` and `#C = n - k`. -/
theorem lemma_6_4_suffix {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) {n k : ℕ} (hk : k ≤ n)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B)
    (hC : ∃ q ∈ G.winsOn ha hb (univ.filter fun i : Fin n ↦ k ≤ i.1),
      q ∈ (G.pow n).questions.support) :
    let C : Finset (Fin n) := univ.filter fun i : Fin n ↦ k ≤ i.1
    ∃ ε : {i // i ∉ C} → ℝ,
      (∀ j, 0 ≤ ε j) ∧
      (∀ j, IsEmbeddable G.questions
        (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map
          fun (x, y) ↦ ((x j, y j), (x, y)))
        (ε j)) ∧
      ∑ j, ε j ≤ 15 * Real.sqrt k *
        Real.sqrt ((n - k : ℕ) * Real.logb 2 (Fintype.card A * Fintype.card B) +
          Real.logb 2 (1 / G.winProbOn ha hb C)) := by
  intro C
  have hcompl_eq : Cᶜ = univ.filter fun i : Fin n ↦ i.1 < k := by
    ext i; simp [C, not_le]
  have hcard_compl : #Cᶜ = k := by
    rw [hcompl_eq]
    have hbij : #(univ.filter fun i : Fin n ↦ i.1 < k) = #(univ : Finset (Fin k)) := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
        (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa only [Finset.card_univ, Fintype.card_fin] using hbij
  have hcard_C : #C = n - k := by
    have hadd := Finset.card_add_card_compl C
    rw [Fintype.card_fin, hcard_compl] at hadd
    omega
  have h := lemma_6_4 G ha hb (C := C) hC
  rwa [hcard_compl, hcard_C] at h

/-- **Lemma 6.5** (exact constant `15`, base-2 logarithms, multiplied out to avoid division by
zero): for any `C ≠ univ`, there exists `j ∉ C` such that
`Pr[W_{insert j C}] ≤
  Pr[W_C] * (v(G) + 15 √(1 / (n - #C)) √(#C log₂(|A||B|) + log₂(1/Pr[W_C])))`. -/
theorem lemma_6_5 {X Y A B : Type*} [Finite X] [Finite Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) {n : ℕ}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) {C : Finset (Fin n)}
    (hCu : C ≠ univ) :
    ∃ j ∉ C, G.winProbOn ha hb (insert j C) ≤ G.winProbOn ha hb C *
      (gameValue G + 15 * Real.sqrt (1 / (n - #C)) *
        Real.sqrt (#C * Real.logb 2 (Fintype.card A * Fintype.card B) +
          Real.logb 2 (1 / G.winProbOn ha hb C))) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  rcases (G.winProbOn_nonneg ha hb C).eq_or_lt with hp | hp
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
    rw [← hp, zero_mul]
    exact hp ▸ G.winProbOn_anti ha hb (Finset.subset_insert j C)
  have hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hp
  obtain ⟨ε, -, hemb, hsum⟩ := lemma_6_4 G ha hb hC
  set Z := #C * Real.logb 2 (Fintype.card A * Fintype.card B) +
    Real.logb 2 (1 / G.winProbOn ha hb C)
  have hcompl : (#Cᶜ : ℝ) = n - #C := by
    rw [Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ C)]
  have hk : (0 : ℝ) < #Cᶜ := by exact_mod_cast Finset.card_pos.mpr hne
  have hcard : Fintype.card {i // i ∉ C} = #Cᶜ := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hfree : (univ : Finset {i // i ∉ C}).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (hcard ▸ Finset.card_pos.mpr hne))
  have hsqrt : (#Cᶜ : ℝ) * Real.sqrt (1 / #Cᶜ) = Real.sqrt (#Cᶜ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
      div_eq_iff (Real.sqrt_pos.mpr hk).ne', Real.mul_self_sqrt hk.le]
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hfree (f := ε)
    (g := fun _ ↦ 15 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z) (by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      calc ∑ i : {i // i ∉ C}, ε i ≤ 15 * Real.sqrt (#Cᶜ) * Real.sqrt Z := hsum
        _ = #Cᶜ * (15 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z) := by rw [← hsqrt]; ring)
  refine ⟨j, j.2, ?_⟩
  rw [← hcompl]
  exact G.winProbOn_insert_le ha hb C j hC ((hemb j).mono hj)

/-- **Lemma 6.5 (Equation (6.20), arbitrary index tuple `i₁, …, i_m`)**:
for any `m < n` and indices `idx : Fin m → Fin n` (possibly with repeats) such that
`Pr[W_{i_1} ∧ ⋯ ∧ W_{i_m}] > 0`, there exists `j` (outside the image of `idx`) with
`Pr[W_j | W_{i_1} ∧ ⋯ ∧ W_{i_m}] ≤ v(G) + 15 √(1/(n-m)) √(m log₂(|A||B|) + log₂(1/Pr[W]))`. -/
theorem lemma_6_5_tuple {X Y A B : Type*} [Finite X] [Finite Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) {n m : ℕ} (hm : m < n)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B)
    (idx : Fin m → Fin n) (hpos : 0 < G.winProbOn ha hb (univ.image idx)) :
    let C := univ.image idx
    ∃ j ∉ C, G.winProbOn ha hb (insert j C) / G.winProbOn ha hb C ≤
      gameValue G + 15 * Real.sqrt (1 / (n - m)) *
        Real.sqrt (m * Real.logb 2 (Fintype.card A * Fintype.card B) +
          Real.logb 2 (1 / G.winProbOn ha hb C)) := by
  intro C
  have hC_le : #C ≤ m := by
    calc #C = #(univ.image idx) := rfl
      _ ≤ #(univ : Finset (Fin m)) := Finset.card_image_le
      _ = m := by simp
  have hCu : C ≠ univ := by
    intro h
    have hc : #C = n := by rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, hle⟩ := lemma_6_5 G ha hb hCu
  refine ⟨j, hj, ?_⟩
  rw [div_le_iff₀ hpos, mul_comm]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
  have hlogAB : 0 ≤ Real.logb 2 (Fintype.card A * Fintype.card B : ℝ) := by
    refine Real.logb_nonneg one_lt_two ?_
    have : 1 ≤ Fintype.card A * Fintype.card B :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    exact_mod_cast this
  have hnm : (0 : ℝ) < n - m := sub_pos.mpr (by exact_mod_cast hm)
  have hC_le_R : (#C : ℝ) ≤ m := by exact_mod_cast hC_le
  have hsub : (n : ℝ) - m ≤ n - #C := by linarith
  gcongr

/-! ### Section 7: The Parallel Repetition Recursion (Lemma 7.1) and Theorem 2.5 -/

/-- Induction helper for Lemma 7.1 with base-2 logarithms and arbitrary ratio `b ≥ v`. -/
private theorem le_pow_of_step_logb {v c ℓ b : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hb : 0 < b) (hvb : v ≤ b) (hc : 0 ≤ c) (hp0 : p 0 = 1)
    (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + Real.sqrt (c / (n - m)) * Real.sqrt (m * ℓ + Real.logb 2 (1 / p m))))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → b ^ (m + 1) ≤ p m →
      c * (m * ℓ + (m + 1) * Real.logb 2 (1 / b)) ≤ (b - v) ^ 2 * (n - m)) :
    p M ≤ b ^ M := by
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm ↦ hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hp1 : p 1 ≤ v := by
        simpa [hp0, Real.logb_one] using hstep 0 (by omega)
      simpa using hp1.trans hvb
    have hnm : (0 : ℝ) < n - m := sub_pos.2 (Nat.cast_lt.2 hmn)
    have hlog : Real.logb 2 (1 / p m) ≤ (m + 1) * Real.logb 2 (1 / b) := by
      have h1 : Real.logb 2 (b ^ (m + 1)) ≤ Real.logb 2 (p m) :=
        Real.logb_le_logb_of_le one_lt_two (pow_pos hb _) hsmall
      rw [one_div, one_div, Real.logb_inv, Real.logb_inv, Real.logb_pow] at *
      push_cast at h1 ⊢
      linarith
    have herr : Real.sqrt (c / (n - m)) * Real.sqrt (m * ℓ + Real.logb 2 (1 / p m)) ≤ b - v := by
      calc Real.sqrt (c / (n - m)) * Real.sqrt (m * ℓ + Real.logb 2 (1 / p m))
          ≤ Real.sqrt (c / (n - m)) * Real.sqrt (m * ℓ + (m + 1) * Real.logb 2 (1 / b)) := by
            gcongr
        _ = Real.sqrt (c / (n - m) * (m * ℓ + (m + 1) * Real.logb 2 (1 / b))) :=
            (Real.sqrt_mul (div_nonneg hc hnm.le) _).symm
        _ ≤ Real.sqrt ((b - v) ^ 2) := by
            gcongr
            rw [div_mul_eq_mul_div, div_le_iff₀ hnm]
            exact hcond m hm (by omega) hsmall
        _ = b - v := Real.sqrt_sq (sub_nonneg.2 hvb)
    calc p (m + 1)
        ≤ p m * (v + Real.sqrt (c / (n - m)) * Real.sqrt (m * ℓ + Real.logb 2 (1 / p m))) :=
          hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith only [herr]) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

/-- **Lemma 7.1**: fix `0 < v < 1`, `c ≥ 12`, `ℓ ≥ 1`, and let `p₀, …, p_n` be a non-increasing
sequence of nonnegative reals with `p₀ = 1` and
`p_{m+1} ≤ p_m (v + √(c / (n - m)) √(m ℓ + log₂ (1 / p_m)))` for all `m < n`.
Then `p_n ≤ (1 - (1 - v)³ / (26 c))^{n / ℓ}`. -/
theorem lemma_7_1 {v c ℓ : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hc : 12 ≤ c) (hℓ : 1 ≤ ℓ)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + Real.sqrt (c / (n - m)) * Real.sqrt (m * ℓ + Real.logb 2 (1 / p m)))) :
    p n ≤ (1 - (1 - v) ^ 3 / (26 * c)) ^ ((n : ℝ) / ℓ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hanti : Antitone p := antitone_nat_of_succ_le hmono
  have hp1 : p 1 ≤ v := by simpa [hp0, Real.logb_one] using hstep 0 hn
  set u := 1 - v with hu
  have hu0 : 0 < u := sub_pos.2 hv1
  have hu1 : u < 1 := by linarith
  have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1.le
  have hc0 : 0 < c := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  set t := (n : ℝ) / ℓ with ht
  have ht0 : 0 ≤ t := by positivity
  have htℓ : t * ℓ = n := by rw [ht]; field_simp
  have hr0 : 0 < 1 - u ^ 3 / (26 * c) := by
    have h1 : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le hu1.le
    have h2 : u ^ 3 / (26 * c) ≤ 1 / (26 * 12) := by gcongr
    linarith
  have hr1 : 1 - u ^ 3 / (26 * c) ≤ 1 := sub_le_self _ (by positivity)
  rcases le_or_gt (u ^ 2 * t) (26 * c) with hA | hB
  · -- Few steps: `p_n ≤ p_1 ≤ v = 1 - u` already lies below the bound.
    calc p n ≤ p 1 := hanti hn
      _ ≤ 1 - u := by linarith only [hp1, hu]
      _ ≤ (1 - u ^ 3 / (26 * c)) ^ t := by
        rcases le_total t 1 with ht1 | ht1
        · calc 1 - u ≤ 1 - u ^ 3 / (26 * c) := by
                have h1 : u ^ 3 ≤ u := by nlinarith [hu0, hu1]
                have h2 : u ^ 3 / (26 * c) ≤ u := by
                  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 26 * c)]
                  nlinarith [hu0, hc, h1]
                linarith
            _ = (1 - u ^ 3 / (26 * c)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 - u ^ 3 / (26 * c)) ^ t := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ht1
        · refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (s := -(u ^ 3 / (26 * c)))
            (by linarith only [hr0]) ht1)
          have hdiv : u ^ 2 * t / (26 * c) ≤ 1 := (div_le_one (by positivity)).2 hA
          have : t * (u ^ 3 / (26 * c)) ≤ u := by
            calc t * (u ^ 3 / (26 * c)) = u * (u ^ 2 * t / (26 * c)) := by ring
              _ ≤ u * 1 := mul_le_mul_of_nonneg_left hdiv hu0.le
              _ = u := mul_one u
          linarith
  -- Many steps: run the induction with ratio `b = 1 - u / 3` and `M = ⌊u² t / (6 c)⌋₊`.
  set b := 1 - u / 3 with hb
  have hb0 : 0 < b := by linarith only [hb, hu1]
  have hb1 : b < 1 := by linarith only [hb, hu0]
  have hb3 : 1 - u ≤ b ^ 3 := by
    have h := one_add_mul_le_pow (a := -(u / 3)) (by linarith only [hu1]) 3
    rw [← sub_eq_add_neg, ← hb] at h
    push_cast at h
    linarith only [h]
  have hlogb : Real.logb 2 (1 / b) ≤ 1 := by
    have hle2 : 1 / b ≤ 2 := (div_le_iff₀ hb0).2 (by linarith only [hb, hu1])
    calc Real.logb 2 (1 / b) ≤ Real.logb 2 2 :=
          Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hb0) hle2
      _ = 1 := Real.logb_self_eq_one one_lt_two
  set M := ⌊u ^ 2 * t / (6 * c)⌋₊
  have hMle : (M : ℝ) ≤ u ^ 2 * t / (6 * c) := Nat.floor_le (by positivity)
  have hMgt : u ^ 2 * t / (6 * c) < M + 1 := Nat.lt_floor_add_one _
  have hMℓ : 6 * c * ((M : ℝ) * ℓ) ≤ u ^ 2 * n := by
    calc 6 * c * ((M : ℝ) * ℓ) ≤ 6 * c * ((u ^ 2 * t / (6 * c)) * ℓ) := by gcongr
      _ = u ^ 2 * (t * ℓ) := by field_simp [hc0.ne']
      _ = u ^ 2 * n := by rw [htℓ]
  have hMn : M ≤ n := Nat.cast_le (α := ℝ).1 <| by
    have h1 : (M : ℝ) ≤ t / (6 * 12) := by
      have : u ^ 2 * t / (6 * c) ≤ 1 * t / (6 * 12) := by gcongr
      linarith
    have h2 : t ≤ n := div_le_self (Nat.cast_nonneg n) hℓ
    linarith
  have hpM := le_pow_of_step_logb hb0 (by linarith only [hu, hb, hu0]) hc0.le hp0 hnn hmono
    hstep hMn fun m hm hmM hbm ↦ by
      -- Since `b^(m+1) ≤ p m ≤ p 1 ≤ v = 1 - u ≤ b^3`, we have `m ≥ 2`.
      have h3 : b ^ (m + 1) ≤ b ^ 3 :=
        hbm.trans ((hanti hm).trans (hp1.trans (by linarith only [hu, hb3])))
      have hm2 : (2 : ℝ) ≤ m :=
        mod_cast Nat.le_of_succ_le_succ ((pow_le_pow_iff_right_of_lt_one₀ hb0 hb1).1 h3)
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hmℓ : (m : ℝ) ≤ m * ℓ := le_mul_of_one_le_right hm0 hℓ
      have hX : (m : ℝ) * ℓ + (m + 1) * Real.logb 2 (1 / b) ≤ 5 / 2 * (m * ℓ) := by
        have h1 : (m + 1 : ℝ) * Real.logb 2 (1 / b) ≤ m + 1 :=
          mul_le_of_le_one_right (by positivity) hlogb
        linarith only [hm2, hmℓ, h1]
      have hmM' : (m : ℝ) ≤ M := Nat.cast_le.2 hmM.le
      have hmn : 6 * c * ((m : ℝ) * ℓ) ≤ u ^ 2 * n :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmM' hℓ0.le) (by positivity)).trans
          hMℓ
      have hum : 72 * (u ^ 2 * m) ≤ u ^ 2 * n := by
        have h1 : 72 * (m : ℝ) ≤ 6 * c * (m * ℓ) := by nlinarith [hc, hmℓ, hm0]
        have h2 : u ^ 2 * m ≤ m := mul_le_of_le_one_left hm0 hu2
        linarith only [h1, h2, hmn]
      have hbv : (b - v) ^ 2 * (n - m) = 4 / 9 * (u ^ 2 * n) - 4 / 9 * (u ^ 2 * m) := by
        simp only [b, u]; ring
      calc c * (m * ℓ + (m + 1) * Real.logb 2 (1 / b))
          ≤ c * (5 / 2 * (m * ℓ)) := mul_le_mul_of_nonneg_left hX hc0.le
        _ = 5 / 12 * (6 * c * (m * ℓ)) := by ring
        _ ≤ 5 / 12 * (u ^ 2 * n) := mul_le_mul_of_nonneg_left hmn (by norm_num)
        _ ≤ (b - v) ^ 2 * (n - m) := by
            rw [hbv]
            linarith only [hum, (by positivity : (0 : ℝ) ≤ u ^ 2 * n)]
  -- Since `u² t > 26 c`, `M ≥ (3 / 26) (u² t / c)`.
  have hMx : 3 * u ^ 2 / (26 * c) * t ≤ M := by
    have hgt1 : 1 < u ^ 2 * t / (26 * c) := (one_lt_div (by positivity)).2 hB
    have hdiff : u ^ 2 * t / (6 * c) - u ^ 2 * t / (26 * c) = 10 / 78 * (u ^ 2 * t / c) := by
      field_simp [hc0.ne']; ring
    have htarget : 3 * u ^ 2 / (26 * c) * t = 9 / 78 * (u ^ 2 * t / c) := by
      field_simp [hc0.ne']; ring
    have hpos_tc : 0 ≤ u ^ 2 * t / c := by positivity
    linarith only [hMgt, hgt1, hdiff, htarget, hpos_tc]
  have hexp0 : 0 ≤ 3 * u ^ 2 / (26 * c) := by positivity
  have hexp1 : 3 * u ^ 2 / (26 * c) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [hu2, hc]
  have hbern : b ^ (3 * u ^ 2 / (26 * c)) ≤ 1 - u ^ 3 / (26 * c) := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(u / 3)) (by linarith only [hu1])
      hexp0 hexp1
    rw [← sub_eq_add_neg, ← hb] at h
    exact h.trans_eq (by ring)
  calc p n ≤ p M := hanti hMn
    _ ≤ b ^ M := hpM
    _ = b ^ (M : ℝ) := (Real.rpow_natCast b M).symm
    _ ≤ b ^ (3 * u ^ 2 / (26 * c) * t) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hMx
    _ = (b ^ (3 * u ^ 2 / (26 * c))) ^ t := Real.rpow_mul hb0.le _ _
    _ ≤ (1 - u ^ 3 / (26 * c)) ^ t := Real.rpow_le_rpow (Real.rpow_nonneg hb0.le _) hbern ht0

/-- **Theorem 2.5 (Parallel Repetition Theorem)**, recalling
`Cslib.PCP.TwoProverGame.value_pow_le`:
for any game `G` with `|A| |B| ≥ 2` and any `n : ℕ`,
`v(G^n) ≤ (1 - (1 - v(G))³ / 6000)^{n / log₂(|A| |B|)}`. -/
theorem theorem_2_5 {X Y A B : Type*} [Finite X] [Finite Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (hAB : 2 ≤ Fintype.card A * Fintype.card B) (n : ℕ) :
    gameValue (parallelRep G n) ≤ (1 - (1 - gameValue G) ^ 3 / 6000) ^
      ((n : ℝ) / Real.logb 2 (Fintype.card A * Fintype.card B)) :=
  G.value_pow_le hAB n

/-- **Theorem 2.5** for a fixed strategy `(ha, hb)` of `G^n`, recalling
`Cslib.PCP.TwoProverGame.winProb_pow_le`. -/
theorem theorem_2_5_strategy {X Y A B : Type*} [Finite X] [Finite Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (hAB : 2 ≤ Fintype.card A * Fintype.card B) {n : ℕ}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) :
    (parallelRep G n).winProb ha hb ≤ (1 - (1 - gameValue G) ^ 3 / 6000) ^
      ((n : ℝ) / Real.logb 2 (Fintype.card A * Fintype.card B)) :=
  G.winProb_pow_le hAB ha hb

/-- **Theorem 2.5** for a game with value at most `1 - ε`, recalling
`Cslib.PCP.TwoProverGame.value_pow_le_of_value_le`. -/
theorem theorem_2_5_of_value_le {X Y A B : Type*} [Finite X] [Finite Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (hAB : 2 ≤ Fintype.card A * Fintype.card B) {ε : ℝ}
    (hv : gameValue G ≤ 1 - ε) (n : ℕ) :
    gameValue (parallelRep G n) ≤ (1 - ε ^ 3 / 6000) ^
      ((n : ℝ) / Real.logb 2 (Fintype.card A * Fintype.card B)) :=
  G.value_pow_le_of_value_le hAB hv n

end Papers.toc_v005a008
