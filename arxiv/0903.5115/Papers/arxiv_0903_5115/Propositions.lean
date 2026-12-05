module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shen Jun, Wu Junde, "The average value inequality in sequential effect algebras",
arXiv:0903.5115v1 (2009-03-29), https://arxiv.org/abs/0903.5115 (Acta Math. Sinica English
Series, 2010(26), 831-836). Original paper copyright (c) 2009 Shen Jun, Wu Junde, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections
5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.EffectAlgebra.Defs
public import PaperLib.Algebra.EffectAlgebra.Sequential

import Mathlib.Tactic.NormNum

/-!
# The Average Value Inequality and Positive Sufficient Criteria

This module formalizes Gudder's average value inequality predicate on sequential effect algebras
together with the positive sufficient criteria and joint domain benchmarks from
`main.tex` (`arXiv:0903.5115v1`, 2009-03-29).

## Main declarations

- `Papers.«arxiv-0903.5115».AverageValueInequality`,
  `Papers.«arxiv-0903.5115».averageValueInequality_def`: Gudder's average value
  inequality (`∀ a b, Orth a b → Orth (a ∘ b) (a ∘ b) → 2(a ∘ b) ≤ a ^ 2 ⊕ b ^ 2`).
- `Papers.«arxiv-0903.5115».orth_sq_of_orth`: orthogonality `a ⊥ b` implies
  `a ^ 2 ⊥ b ^ 2`.
- `Papers.«arxiv-0903.5115».prop_1`,
  `Papers.«arxiv-0903.5115».prop_1_of_orth`: comparability (`a ≤ b ∨ b ≤ a`) and
  sequential independence (`a ∣ b`) together with `a ^ 2 ⊥ b ^ 2` (or `a ⊥ b`) imply
  `(a ∘ b) ⊥ (a ∘ b)` and `2(a ∘ b) ≤ a ^ 2 ⊕ b ^ 2`.
- `Papers.«arxiv-0903.5115».prop_2`,
  `Papers.«arxiv-0903.5115».averageValueInequality_of_isOrthoalgebra`: if `a ⊥ b` and at least
  one of `a` or `b` is sharp, then `(a ∘ b) ⊥ (a ∘ b)` and `2(a ∘ b) ≤ a ^ 2 ⊕ b ^ 2`; in
  particular, every sequential orthoalgebra satisfies `AverageValueInequality`.
- `Papers.«arxiv-0903.5115».prop_1_benchmark_orth_icc_rat`,
  `Papers.«arxiv-0903.5115».prop_1_benchmark_sq_orth_not_orth_icc_rat`,
  `Papers.«arxiv-0903.5115».prop_2_benchmark_prod_bool_icc_rat`: non-degenerate
  intended-domain joint satisfiability witnesses on `Set.Icc (0 : ℚ) 1` and
  `Bool × Set.Icc (0 : ℚ) 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0903.5115v1`, 2009-03-29):
- Gudder's 23rd problem (abstract, lines 56–60; introduction, lines 144–149):
  `AverageValueInequality`.
- Proposition 1 (lines 160–185): `orth_sq_of_orth`, `prop_1`, `prop_1_of_orth`.
- Proposition 2 (lines 190–197): `prop_2`, `averageValueInequality_of_isOrthoalgebra`.
-/

public section

namespace Papers.arxiv_0903_5115

open QuantumLogic QuantumLogic.EffectAlgebra QuantumLogic.SequentialEffectAlgebra

variable (E : Type*) [SequentialEffectAlgebra E]

/-- Gudder's average value inequality on a sequential effect algebra `E`: for all `a, b : E`,
if `a ⊥ b` and `(a ∘ b) ⊥ (a ∘ b)`, then `2(a ∘ b) ≤ a ^ 2 ⊕ b ^ 2`. -/
def AverageValueInequality : Prop :=
  ∀ a b : E, Orth a b → Orth (sprod a b) (sprod a b) → twoSum (sprod a b) ≤ osum (sq a) (sq b)

/-- Definitional unfolding of `AverageValueInequality`. -/
theorem averageValueInequality_def :
    AverageValueInequality E ↔
      ∀ a b : E, Orth a b → Orth (sprod a b) (sprod a b) →
        twoSum (sprod a b) ≤ osum (sq a) (sq b) :=
  Iff.rfl

variable {E}

/-- Orthogonality of `a` and `b` implies orthogonality of their squares `a ^ 2` and `b ^ 2`
since `a ^ 2 ≤ a` and `b ^ 2 ≤ b`. -/
theorem orth_sq_of_orth {a b : E} (hab : Orth a b) : Orth (sq a) (sq b) :=
  orth_mono (sq_le_self a) (sq_le_self b) hab

private lemma prop_1_le {a b : E} (hsq : Orth (sq a) (sq b)) (hle : a ≤ b)
    (hind : SeqIndep a b) :
    Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) := by
  let c := odiff b a
  have hac_oadd : oadd a c = some b := oadd_odiff hle
  have hac_orth : Orth a c := orth_odiff hle
  have hb_eq : osum a c = b := osum_odiff hle
  have hcb_ind : sprod c b = sprod b c := seqIndep_iff.mp (seqIndep_right_of_oadd hac_oadd hind)
  have hac_ind : sprod a c = sprod c a := seqIndep_iff.mp (seqIndep_odiff_of_le hle hind)
  have hab_ind : sprod a b = sprod b a := seqIndep_iff.mp hind
  have hcb_eq : sprod c b = osum (sprod c a) (sq c) := by
    conv_lhs => rw [← hb_eq]
    exact sprod_osum c hac_orth
  have hca_sqc_orth : Orth (sprod c a) (sq c) := orth_sprod_of_orth c hac_orth
  have hba_bc_orth : Orth (sprod b a) (sprod b c) := orth_sprod_of_orth b hac_orth
  have hab_cb_orth : Orth (sprod a b) (sprod c b) := by
    rwa [← hab_ind, ← hcb_ind] at hba_bc_orth
  have hab_ca_sqc_orth : Orth (sprod a b) (osum (sprod c a) (sq c)) := hcb_eq ▸ hab_cb_orth
  have hb2_eq : sq b = osum (sprod a b) (sprod c b) := by
    have h := sprod_osum b hac_orth
    rw [hb_eq, ← sq_def b, ← hab_ind, ← hcb_ind] at h
    exact h
  have hab_ca_orth : Orth (sprod a b) (sprod c a) :=
    (orth_assoc_iff.mpr ⟨hca_sqc_orth, hab_ca_sqc_orth⟩).1
  have hab_ca_sqc_orth2 : Orth (osum (sprod a b) (sprod c a)) (sq c) :=
    (orth_assoc_iff.mpr ⟨hca_sqc_orth, hab_ca_sqc_orth⟩).2
  have hab_sum_eq : osum (sq a) (sprod c a) = sprod a b := by
    have h := sprod_osum a hac_orth
    rw [hb_eq, ← sq_def a, hac_ind] at h
    exact h.symm
  have hb2_assoc : sq b = osum (osum (sprod a b) (sprod c a)) (sq c) := by
    rw [hb2_eq, hcb_eq]
    exact (osum_assoc hab_ca_orth hab_ca_sqc_orth2).symm
  have hsq_expanded : Orth (sq a) (osum (osum (sprod a b) (sprod c a)) (sq c)) :=
    hb2_assoc ▸ hsq
  have h_a_mid : Orth (sq a) (osum (sprod a b) (sprod c a)) :=
    (orth_assoc_iff.mpr ⟨hab_ca_sqc_orth2, hsq_expanded⟩).1
  have h_a_mid_c : Orth (osum (sq a) (osum (sprod a b) (sprod c a))) (sq c) :=
    (orth_assoc_iff.mpr ⟨hab_ca_sqc_orth2, hsq_expanded⟩).2
  have h_ca_ab_orth : Orth (sprod c a) (sprod a b) := orth_symm hab_ca_orth
  have h_a_mid' : Orth (sq a) (osum (sprod c a) (sprod a b)) := by
    rwa [osum_comm (sprod a b) (sprod c a)] at h_a_mid
  have h_sqa_ca : Orth (sq a) (sprod c a) :=
    (orth_assoc_iff.mpr ⟨h_ca_ab_orth, h_a_mid'⟩).1
  have h_sum_ab : Orth (osum (sq a) (sprod c a)) (sprod a b) :=
    (orth_assoc_iff.mpr ⟨h_ca_ab_orth, h_a_mid'⟩).2
  have horth_ab : Orth (sprod a b) (sprod a b) := by
    rwa [hab_sum_eq] at h_sum_ab
  have h_mid_eq : osum (sq a) (osum (sprod a b) (sprod c a)) = twoSum (sprod a b) := by
    rw [osum_comm (sprod a b) (sprod c a), ← osum_assoc h_sqa_ca h_sum_ab, hab_sum_eq, twoSum_def]
  have h_two_orth : Orth (twoSum (sprod a b)) (sq c) := h_mid_eq ▸ h_a_mid_c
  have h_total_eq : osum (sq a) (sq b) = osum (twoSum (sprod a b)) (sq c) := by
    rw [hb2_assoc, ← osum_assoc h_a_mid h_a_mid_c, h_mid_eq]
  exact ⟨horth_ab, h_total_eq ▸ le_osum_left h_two_orth⟩

/-- In any sequential effect algebra `E`, if `a ^ 2 ⊥ b ^ 2`, `a ≤ b ∨ b ≤ a`, and `a ∣ b`,
then `(a ∘ b) ⊥ (a ∘ b)` and `2(a ∘ b) ≤ a ^ 2 ⊕ b ^ 2`. -/
theorem prop_1 (a b : E) (hsq : Orth (sq a) (sq b)) (hle : a ≤ b ∨ b ≤ a)
    (hind : SeqIndep a b) :
    Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) := by
  rcases hle with hab | hba
  · exact prop_1_le hsq hab hind
  · obtain ⟨horth, hle'⟩ := prop_1_le (orth_symm hsq) hba (seqIndep_symm hind)
    have hind' : sprod a b = sprod b a := seqIndep_iff.mp hind
    rw [← hind'] at horth hle'
    rw [osum_comm (sq b) (sq a)] at hle'
    exact ⟨horth, hle'⟩

/-- Variant of the comparability criterion where `a ^ 2 ⊥ b ^ 2` is deduced from `a ⊥ b`. -/
theorem prop_1_of_orth (a b : E) (hab : Orth a b) (hle : a ≤ b ∨ b ≤ a) (hind : SeqIndep a b) :
    Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) :=
  prop_1 a b (orth_sq_of_orth hab) hle hind

/-- In any sequential effect algebra `E`, if `a ⊥ b` and at least one of `a` or `b` is sharp,
then `(a ∘ b) ⊥ (a ∘ b)` and `2(a ∘ b) ≤ a ^ 2 ⊕ b ^ 2`. -/
theorem prop_2 (a b : E) (hab : Orth a b) (hs : IsSharp a ∨ IsSharp b) :
    Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) := by
  have h0 : sprod a b = 0 := by
    rcases hs with ha | hb
    · exact sprod_eq_zero_of_isSharp_of_orth ha hab
    · exact sprod_eq_zero_right_of_isSharp_of_orth hb (orth_symm hab)
  rw [h0, twoSum_zero]
  exact ⟨orth_zero_right 0, zero_le _⟩

/-- Every sequential effect algebra whose underlying effect algebra is an orthoalgebra (every
element is sharp) satisfies Gudder's average value inequality. -/
theorem averageValueInequality_of_isOrthoalgebra (h : EffectAlgebra.IsOrthoalgebra E) :
    AverageValueInequality E :=
  fun a b hab _ ↦ (prop_2 a b hab (Or.inl (h a))).2

/-! ### Joint Non-Vacuity Benchmarks -/

/-- Non-degenerate intended-domain witness in `Set.Icc (0 : ℚ) 1` for the orthogonal-pair
comparability criterion (`a = 1 / 3`, `b = 1 / 2`, both non-sharp and nonzero, `a ∘ b = 1 / 6`). -/
theorem prop_1_benchmark_orth_icc_rat :
    let a : Set.Icc (0 : ℚ) 1 := ⟨1 / 3, by norm_num⟩
    let b : Set.Icc (0 : ℚ) 1 := ⟨1 / 2, by norm_num⟩
    Orth a b ∧ (a ≤ b ∨ b ≤ a) ∧ SeqIndep a b ∧ sprod a b ≠ 0 ∧
      Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) := by
  intro a b
  have hab : Orth a b := by rw [orth_icc_iff]; norm_num [a, b]
  have hle : a ≤ b ∨ b ≤ a := Or.inl (by change (1 / 3 : ℚ) ≤ 1 / 2; norm_num)
  have hind : SeqIndep a b := isCommutative_icc a b
  have hne : sprod a b ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [a, b] at hv
  obtain ⟨horth, hineq⟩ := prop_1_of_orth a b hab hle hind
  exact ⟨hab, hle, hind, hne, horth, hineq⟩

/-- Non-degenerate witness in `Set.Icc (0 : ℚ) 1` (`a = 3 / 5`, `b = 4 / 5`) demonstrating that
the `a ^ 2 ⊥ b ^ 2` hypothesis is strictly weaker than `a ⊥ b` while still satisfying the
average value inequality (`2 * (12 / 25) = 24 / 25 ≤ 9 / 25 + 16 / 25 = 1`). -/
theorem prop_1_benchmark_sq_orth_not_orth_icc_rat :
    let a : Set.Icc (0 : ℚ) 1 := ⟨3 / 5, by norm_num⟩
    let b : Set.Icc (0 : ℚ) 1 := ⟨4 / 5, by norm_num⟩
    ¬ Orth a b ∧ Orth (sq a) (sq b) ∧ (a ≤ b ∨ b ≤ a) ∧ SeqIndep a b ∧
      Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) := by
  intro a b
  have hnot : ¬ Orth a b := by rw [orth_icc_iff]; norm_num [a, b]
  have hsq : Orth (sq a) (sq b) := by rw [orth_icc_iff]; norm_num [a, b]
  have hle : a ≤ b ∨ b ≤ a := Or.inl (by change (3 / 5 : ℚ) ≤ 4 / 5; norm_num)
  have hind : SeqIndep a b := isCommutative_icc a b
  obtain ⟨horth, hineq⟩ := prop_1 a b hsq hle hind
  exact ⟨hnot, hsq, hle, hind, horth, hineq⟩

/-- Non-degenerate mixed sharp/unsharp witness in `Bool × Set.Icc (0 : ℚ) 1` jointly
inhabiting the hypotheses of the sharp-orthogonality criterion with `a = (true, 0) ∉ {0, 1}`,
`b = (false, 1 / 2) ∉ {0, 1}`, `IsSharp a`, `¬ IsSharp b`, and `a ⊥ b`. -/
theorem prop_2_benchmark_prod_bool_icc_rat :
    let a : Bool × Set.Icc (0 : ℚ) 1 := (true, 0)
    let b : Bool × Set.Icc (0 : ℚ) 1 := (false, ⟨1 / 2, by norm_num⟩)
    a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ Orth a b ∧ IsSharp a ∧ ¬ IsSharp b ∧
      Orth (sprod a b) (sprod a b) ∧ twoSum (sprod a b) ≤ osum (sq a) (sq b) := by
  intro a b
  have ha0 : a ≠ 0 := by intro h; cases congrArg Prod.fst h
  have ha1 : a ≠ 1 := by
    intro h
    have hv := congrArg (fun p : Bool × Set.Icc (0 : ℚ) 1 ↦ (p.2 : ℚ)) h
    norm_num [a] at hv
  have hb0 : b ≠ 0 := by
    intro h
    have hv := congrArg (fun p : Bool × Set.Icc (0 : ℚ) 1 ↦ (p.2 : ℚ)) h
    norm_num [b] at hv
  have hb1 : b ≠ 1 := by intro h; cases congrArg Prod.fst h
  have hab : Orth a b := by
    rw [orth_prod_iff]
    refine ⟨by simp [a, b], ?_⟩
    rw [orth_icc_iff]
    norm_num [a, b]
  have hsa : IsSharp a :=
    isSharp_prod_iff.mpr ⟨isSharp_bool true, isSharp_zero_icc_rat⟩
  have hnsb : ¬ IsSharp b := by
    rw [isSharp_prod_iff]
    rintro ⟨_, h2⟩
    exact not_isSharp_half_icc_rat h2
  obtain ⟨horth, hineq⟩ := prop_2 a b hab (Or.inl hsa)
  exact ⟨ha0, ha1, hb0, hb1, hab, hsa, hnsb, horth, hineq⟩

end Papers.arxiv_0903_5115
