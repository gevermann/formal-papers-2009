module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Muzaffar, Konstantine Zelator,
   "Pythagorean Triangles with Repeated Digits -- Different Bases", arXiv:0908.3866 (v1),
   https://arxiv.org/abs/0908.3866. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0908_3866.Defs
public import Papers.arxiv_0908_3866.BaseFour
public import Papers.arxiv_0908_3866.BaseThreeAndSmallDigits
public import Papers.arxiv_0908_3866.FamiliesAndCorollaries

import Mathlib.Tactic.Linarith

/-!
# Pythagorean Triangles with Repeated Digits — Different Bases (`arXiv:0908.3866v1`)

Complete Lean 4 formalization of Habib Muzaffar and Konstantine Zelator,
*"Pythagorean Triangles with Repeated Digits -- Different Bases"* (`arXiv:0908.3866v1`, 2009),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

* `Papers.«arxiv-0908.3866».Defs`: base-`b` repeated-digit notation `repdigit b d k` (`d_{k,b}`),
  Type 1 (`IsType1Triangle`) and Type 2 (`IsType2Triangle`) repeated-digit Pythagorean triangles
  (Section 2, Definition 2), Zerger's witness `(216, 630, 666)`, non-primitivity, Remarks 1 & 2,
  and the positive-integer parametric classification of Pythagorean triples (Section 4, Eq. (1)).
* `Papers.«arxiv-0908.3866».BaseFour`: Theorem 1 (`no_type2_base_four`) and Theorem 2
  (`type1_base_four_iff`, `type1_base_four_unique_sides`) for base `b = 4`.
* `Papers.«arxiv-0908.3866».BaseThreeAndSmallDigits`: Theorem 3 (`no_type2_base_three`) and
  Theorem 4 (`no_type1_base_three`) for base `b = 3`, and Theorem 5
  (`no_type2_exp_two_digit_le_four`) for `k = 2` and `2 ≤ d ≤ 4`.
* `Papers.«arxiv-0908.3866».FamiliesAndCorollaries`: the Basic Principle (`basic_principle`),
  the five infinite parametric families `F₁`, `F₂`, `S₁`, `S₂`, `U` for `k = 2` (Section 6),
  and the existence/non-existence corollaries for odd and even digits `d` (Section 7).
* `Papers.«arxiv-0908.3866».exists_type2_exp_two_iff`,
  `Papers.«arxiv-0908.3866».exists_type1_exp_two_iff`: complete characterizations of digits `d`
  admitting a `T₂(2, b, d)` or `T₁(2, b, d)` triangle for some base `b`.
-/

public section

namespace Papers.arxiv_0908_3866

/-- Complete characterization for `k = 2` of digits `d` admitting a Type 2 triangle `T₂(2, b, d)`
for some base `b`: combining Theorem 5 (`2 ≤ d ≤ 4`) with the Corollaries of Families `F₁` and
`F₂` (`5 ≤ d`). -/
theorem exists_type2_exp_two_iff (d : ℕ) :
    (∃ b : ℕ, IsType2Triangle 2 b d) ↔ 5 ≤ d := by
  constructor
  · rintro ⟨b, h⟩
    have hd2 : 2 ≤ d := h.two_le_digit
    by_contra hd5
    exact no_type2_exp_two_digit_le_four hd2 (by omega) h
  · intro hd5
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hodd
    · exact ⟨((k + k) ^ 2 - 8) / 4, exists_type2_exp_two_of_even ⟨k, rfl⟩ (by omega)⟩
    · exact ⟨(d ^ 2 - 3) / 2, exists_type2_exp_two_of_odd hodd hd5⟩

/-- Complete characterization for `k = 2` of digits `d` admitting a Type 1 triangle `T₁(2, b, d)`
for some base `b`: combining the Remark for `d = 2, 4` with the Corollaries of Families `S₁` and
`S₂`. -/
theorem exists_type1_exp_two_iff (d : ℕ) :
    (∃ b : ℕ, IsType1Triangle 2 b d) ↔ d = 3 ∨ 5 ≤ d := by
  constructor
  · rintro ⟨b, h⟩
    have hd2 : 2 ≤ d := h.two_le_digit
    by_cases hd3 : d = 3
    · exact Or.inl hd3
    · by_cases hd5 : 5 ≤ d
      · exact Or.inr hd5
      · have hd24 : d = 2 ∨ d = 4 := by omega
        rcases hd24 with rfl | rfl
        · exact absurd h (no_type1_exp_two_digit_two b)
        · exact absurd h (no_type1_exp_two_digit_four b)
  · rintro (rfl | hd5)
    · exact ⟨(3 ^ 2 - 1) / 2, exists_type1_exp_two_of_odd (by decide) (by decide)⟩
    · rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hodd
      · exact ⟨(k + k) ^ 2 / 4, exists_type1_exp_two_of_even ⟨k, rfl⟩ (by omega)⟩
      · exact ⟨(d ^ 2 - 1) / 2, exists_type1_exp_two_of_odd hodd (by omega)⟩

end Papers.arxiv_0908_3866
