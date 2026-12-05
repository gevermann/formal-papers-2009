module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shen Jun, Wu Junde, "The average value inequality in sequential effect algebras",
arXiv:0903.5115v1 (2009-03-29), https://arxiv.org/abs/0903.5115 (Acta Math. Sinica English
Series, 2010(26), 831-836). Original paper copyright (c) 2009 Shen Jun, Wu Junde, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections
5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_0903_5115.Propositions
public import Papers.arxiv_0903_5115.Counterexample

import Mathlib.Tactic.NormNum

/-!
# Refutation of the Average Value Inequality and Sign Discrepancy Verification

This module formalizes the main negative resolution of Gudder's 23rd problem from
`main.tex` (`arXiv:0903.5115v1`, 2009-03-29) together with an explicit
counterexample and repaired identity for the single typographic sign discrepancy in the verification
of `(SEA4)`.

## Main declarations

- `Papers.«arxiv-0903.5115».thm_1_witness`: explicit verification in `E₀` that
  `c_{1,0,0} ⊥ c_{0,1,0}`, `c_{1,0,0} ⊕ c_{0,1,0} = c_{1,1,0}`,
  `c_{1,0,0} ∘ c_{0,1,0} = a₁`, `(c_{1,0,0} ∘ c_{0,1,0}) ⊥ (c_{1,0,0} ∘ c_{0,1,0})`,
  `2(c_{1,0,0} ∘ c_{0,1,0}) = a₂`, `(c_{1,0,0}) ^ 2 = 0`, `(c_{0,1,0}) ^ 2 = 0`, and
  `¬ (2(c_{1,0,0} ∘ c_{0,1,0}) ≤ (c_{1,0,0}) ^ 2 ⊕ (c_{0,1,0}) ^ 2)`.
- `Papers.«arxiv-0903.5115».not_averageValueInequality_counterexampleElem`:
  `¬ AverageValueInequality CounterexampleElem`.
- `Papers.«arxiv-0903.5115».thm_1`: there exists a sequential effect algebra in which
  Gudder's average value inequality fails.
- `Papers.«arxiv-0903.5115».erratum_sea4_d_sign_counterexample`,
  `Papers.«arxiv-0903.5115».erratum_sea4_d_sign_repaired`: disproof of the `- t`
  sign printed in `(SEA4)` for `b_n ∘ (d_{i,k,m} ∘ d_{r,s,t})` and its repaired `+ t` identity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0903.5115v1`, 2009-03-29):
- Theorem 1 (lines 491–500): `thm_1_witness`, `not_averageValueInequality_counterexampleElem`,
  `thm_1`.
- Verification of `(SEA4)` in Proposition 3 (lines 468–470): `erratum_sea4_d_sign_counterexample`,
  `erratum_sea4_d_sign_repaired`.

## Formalization notes

See `Papers/arxiv-0903.5115/README.md` (`## Formalization Notes`) for details of the `- t` vs `+ t`
sign discrepancy in the `(SEA4)` calculation for `b_n ∘ (d_{i,k,m} ∘ d_{r,s,t})`
(`main.tex:468–470`).
-/

public section

namespace Papers.arxiv_0903_5115

open QuantumLogic QuantumLogic.EffectAlgebra QuantumLogic.SequentialEffectAlgebra

/-- Explicit witness computation in `E₀` refuting the average value inequality on the orthogonal
pair `(c_{1,0,0}, c_{0,1,0})`. -/
theorem thm_1_witness :
    let c₁₀₀ : CounterexampleElem := CounterexampleElem.c 1 0 (by decide) 0
    let c₀₁₀ : CounterexampleElem := CounterexampleElem.c 0 1 (by decide) 0
    Orth c₁₀₀ c₀₁₀ ∧
      osum c₁₀₀ c₀₁₀ = CounterexampleElem.c 1 1 (by decide) 0 ∧
      sprod c₁₀₀ c₀₁₀ = CounterexampleElem.a 1 ∧
      Orth (sprod c₁₀₀ c₀₁₀) (sprod c₁₀₀ c₀₁₀) ∧
      twoSum (sprod c₁₀₀ c₀₁₀) = CounterexampleElem.a 2 ∧
      sq c₁₀₀ = 0 ∧
      sq c₀₁₀ = 0 ∧
      ¬ (twoSum (sprod c₁₀₀ c₀₁₀) ≤ osum (sq c₁₀₀) (sq c₀₁₀)) := by
  intro c₁₀₀ c₀₁₀
  have hadd_c : oadd c₁₀₀ c₀₁₀ = some (CounterexampleElem.c 1 1 (by decide) 0) :=
    oadd_c_c 1 0 (by decide) 0 0 1 (by decide) 0
  have horth_c : Orth c₁₀₀ c₀₁₀ := orth_iff_exists.mpr ⟨_, hadd_c⟩
  have hosum_c : osum c₁₀₀ c₀₁₀ = CounterexampleElem.c 1 1 (by decide) 0 :=
    osum_of_oadd_eq_some hadd_c
  have hsprod_c : sprod c₁₀₀ c₀₁₀ = CounterexampleElem.a 1 :=
    sprod_c_c_of_ne_zero 1 0 (by decide) 0 0 1 (by decide) 0 (by decide)
  have hadd_a : oadd (CounterexampleElem.a 1) (CounterexampleElem.a 1) =
      some (CounterexampleElem.a 2) :=
    oadd_a_a 1 1
  have horth_aa : Orth (sprod c₁₀₀ c₀₁₀) (sprod c₁₀₀ c₀₁₀) := by
    rw [hsprod_c]
    exact orth_iff_exists.mpr ⟨_, hadd_a⟩
  have htwo : twoSum (sprod c₁₀₀ c₀₁₀) = CounterexampleElem.a 2 := by
    rw [hsprod_c]
    exact twoSum_of_oadd_self_eq_some hadd_a
  have hsq₁ : sq c₁₀₀ = 0 := by
    rw [sq_def]
    exact sprod_c_c_of_eq_zero 1 0 (by decide) 0 1 0 (by decide) 0 (by decide)
  have hsq₂ : sq c₀₁₀ = 0 := by
    rw [sq_def]
    exact sprod_c_c_of_eq_zero 0 1 (by decide) 0 0 1 (by decide) 0 (by decide)
  have hnot : ¬ (twoSum (sprod c₁₀₀ c₀₁₀) ≤ osum (sq c₁₀₀) (sq c₀₁₀)) := by
    rw [htwo, hsq₁, hsq₂, osum_zero]
    exact not_a_le_zero 2
  exact ⟨horth_c, hosum_c, hsprod_c, horth_aa, htwo, hsq₁, hsq₂, hnot⟩

/-- The commutative sequential effect algebra `E₀` does not satisfy Gudder's average value
inequality. -/
theorem not_averageValueInequality_counterexampleElem :
    ¬ AverageValueInequality CounterexampleElem := by
  intro havg
  rw [averageValueInequality_def] at havg
  obtain ⟨horth, _, _, horth2, _, _, _, hnot⟩ := thm_1_witness
  exact hnot (havg (CounterexampleElem.c 1 0 (by decide) 0)
    (CounterexampleElem.c 0 1 (by decide) 0) horth horth2)

/-- Gudder's average value inequality does not hold in every sequential effect algebra. -/
theorem thm_1 :
    ∃ (E : Type) (inst : SequentialEffectAlgebra E), ¬ @AverageValueInequality E inst :=
  ⟨CounterexampleElem, inferInstance, not_averageValueInequality_counterexampleElem⟩

/-- Explicit counterexample in `E₀` refuting the `- t` sign in the printed formula
`b_n ∘ (d_{i,k,m} ∘ d_{r,s,t}) = d_{i+r, k+s, n+m-t-is-kr}` at `n = 1`, `(i,k,m) = (1,0,0)`,
and `(r,s,t) = (1,0,1)`. -/
theorem erratum_sea4_d_sign_counterexample :
    let h10 : 1 ^ 2 + 0 ^ 2 ≠ 0 := by decide
    let h20 : (1 + 1) ^ 2 + (0 + 0) ^ 2 ≠ 0 := by decide
    let x := CounterexampleElem.b 1
    let y := CounterexampleElem.d 1 0 h10 0
    let z := CounterexampleElem.d 1 0 h10 1
    sprod x (sprod y z) = CounterexampleElem.d (1 + 1) (0 + 0) h20 2 ∧
      sprod x (sprod y z) ≠
        CounterexampleElem.d (1 + 1) (0 + 0) h20
          ((1 : ℤ) + 0 - 1 - (1 : ℤ) * 0 - (0 : ℤ) * 1) := by
  intro h10 h20 x y z
  have heq : sprod x (sprod y z) = CounterexampleElem.d (1 + 1) (0 + 0) h20 2 := by
    simp [x, y, z]
  have hne : sprod x (sprod y z) ≠
      CounterexampleElem.d (1 + 1) (0 + 0) h20
        ((1 : ℤ) + 0 - 1 - (1 : ℤ) * 0 - (0 : ℤ) * 1) := by
    rw [heq]
    intro hbad
    have hidx : (2 : ℤ) = (1 : ℤ) + 0 - 1 - (1 : ℤ) * 0 - (0 : ℤ) * 1 :=
      (CounterexampleElem.d.inj hbad).2.2
    norm_num at hidx
  exact ⟨heq, hne⟩

/-- Corrected `(SEA4)` identity for `b_n`, `d_{i,k,m}`, `d_{r,s,t}` establishing that all three
nested products equal `d_{i+r, k+s, n+m+t-is-kr}`. -/
theorem erratum_sea4_d_sign_repaired (n : ℕ+) (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
    (r s : ℕ) (hrs : r ^ 2 + s ^ 2 ≠ 0) (t : ℤ) :
    sprod (CounterexampleElem.b n)
          (sprod (CounterexampleElem.d i k hik m) (CounterexampleElem.d r s hrs t)) =
        CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
          ((n : ℤ) + m + t - (i : ℤ) * s - (k : ℤ) * r) ∧
      sprod (CounterexampleElem.d r s hrs t)
          (sprod (CounterexampleElem.b n) (CounterexampleElem.d i k hik m)) =
        CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
          ((n : ℤ) + m + t - (i : ℤ) * s - (k : ℤ) * r) ∧
      sprod (CounterexampleElem.d i k hik m)
          (sprod (CounterexampleElem.b n) (CounterexampleElem.d r s hrs t)) =
        CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
          ((n : ℤ) + m + t - (i : ℤ) * s - (k : ℤ) * r) :=
  sprod_b_sprod_d_d n i k hik m r s hrs t

end Papers.arxiv_0903_5115
