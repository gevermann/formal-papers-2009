module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Jun, Wu Junde, "Remarks on the
   sequential effect algebras", arXiv:0903.5116 (v1), https://arxiv.org/abs/0903.5116v1, DOI:
   https://doi.org/10.1016/S0034-4877(09)90015-5. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EffectAlgebra.Defs
public import PaperLib.Algebra.EffectAlgebra.HorizontalSum
public import PaperLib.Algebra.EffectAlgebra.HorizontalSumSequential
public import PaperLib.Algebra.EffectAlgebra.PartialMultiple
public import PaperLib.Algebra.EffectAlgebra.Sequential
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_0903_5116.Example2Defs
public import Papers.arxiv_0903_5116.Example2Model

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniqueness of Partial Multiples and Counterexamples in Sequential Effect Algebras

This module formalizes Section 3 of Shen Jun and Wu Junde, *"Remarks on the sequential effect
algebras"* (`arXiv:0903.5116v1`), establishing the uniqueness criterion for $n_0$-th partial
multiples (`n₀ ≥ 2`) in a sequential effect algebra together with the two counterexamples showing
that neither sequential independence nor sharpness can be omitted.

## Main declarations

- `Papers.arxiv_0903_5116.theorem_3`: if $n_0 a = n_0 b = c$ for $n_0 \ge 2$ in a sequential
  effect algebra $E$ with $c \in E_s$ sharp and $a \mid b$ sequentially independent, then $a = b$.
- `Papers.arxiv_0903_5116.theorem_3_nonvacuous`: joint non-vacuity witness showing that on
  `HorizontalSumEA unitInterval unitInterval`, $a = \widehat{1 / n_0}$ is neither $0$ nor $1$ and
  satisfies all hypotheses of `theorem_3` with $b = a$ and $c = 1$.
- `Papers.arxiv_0903_5116.example1Unit`, `Papers.arxiv_0903_5116.example1A`,
  `Papers.arxiv_0903_5116.example1B`, `Papers.arxiv_0903_5116.example_1_witness`,
  `Papers.arxiv_0903_5116.example_1`: horizontal sum counterexample $[0, 1] \boxplus [0, 1]$
  with $a = \widehat{1 / n_0}$ and $b = \check{1 / n_0}$ satisfying $n_0 a = n_0 b = 1 \in E_s$
  and $a \neq b$, while $a \circ b \neq b \circ a$.
- `Papers.arxiv_0903_5116.example_2_witness`, `Papers.arxiv_0903_5116.example_2`: sequential
  effect algebra $E_0 = \{0, 1, a_{n,m}, b_{n,m} \mid m \le n_0 - 1,\, n^2 + m^2 \neq 0\}$ where
  $a = a_{1,0}$ and $b = a_{0,1}$ are sequentially independent with $n_0 a = n_0 b = a_{n_0, 0}$
  and $a \neq b$, while $a_{n_0, 0} \circ a_{n_0, 0} = 0$ so $a_{n_0, 0} \notin (E_0)_s$.

## Source correspondence

Corresponds to Section 3 (*An addition property of sequential effect algebras*) of
`arXiv:0903.5116v1`:
- **Theorem 3**: `Papers.arxiv_0903_5116.theorem_3`,
  `Papers.arxiv_0903_5116.theorem_3_nonvacuous`.
- **Example 1**: `Papers.arxiv_0903_5116.example1Unit`, `Papers.arxiv_0903_5116.example1A`,
  `Papers.arxiv_0903_5116.example1B`, `Papers.arxiv_0903_5116.example_1_witness`,
  `Papers.arxiv_0903_5116.example_1`.
- **Example 2**: `Papers.arxiv_0903_5116.example_2_witness`, `Papers.arxiv_0903_5116.example_2`
  on `Papers.arxiv_0903_5116.Example2SEA`.
-/

public section

namespace Papers.arxiv_0903_5116

open QuantumLogic

/-! ### Uniqueness of Partial Multiples -/

/-- If `n₀ • a = n₀ • b = c` for `n₀ ≥ 2` in a sequential effect algebra with `c` sharp and
`SeqIndep a b`, then `a = b`. -/
theorem theorem_3 {E : Type*} [SequentialEffectAlgebra E]
    {a b c : E} {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (ha : EffectAlgebra.IsNSMulDefined n₀ a) (hb : EffectAlgebra.IsNSMulDefined n₀ b)
    (hac : EffectAlgebra.nsmul n₀ a ha = c) (hbc : EffectAlgebra.nsmul n₀ b hb = c)
    (hc : c ∈ EffectAlgebra.sharpSet E)
    (hab : SequentialEffectAlgebra.SeqIndep a b) :
    a = b := by
  have hn1 : 1 ≤ n₀ := by omega
  have ha_le : a ≤ c := EffectAlgebra.le_of_nsmul_eq hn1 ha hac
  have hb_le : b ≤ c := EffectAlgebra.le_of_nsmul_eq hn1 hb hbc
  have hc_sharp : EffectAlgebra.IsSharp c := (EffectAlgebra.mem_sharpSet_iff).mp hc
  have ha_eq : a = SequentialEffectAlgebra.sprod a c :=
    ((SequentialEffectAlgebra.le_iff_sprod_eq_right_of_isSharp hc_sharp).mp ha_le).symm
  have hb_eq : b = SequentialEffectAlgebra.sprod b c :=
    ((SequentialEffectAlgebra.le_iff_sprod_eq_right_of_isSharp hc_sharp).mp hb_le).symm
  have hopt_a : EffectAlgebra.nsmulOpt n₀ (SequentialEffectAlgebra.sprod a b) =
      some (SequentialEffectAlgebra.sprod a c) :=
    SequentialEffectAlgebra.nsmulOpt_eq_some_sprod
      ((EffectAlgebra.nsmulOpt_eq_some hb).trans (congrArg some hbc))
  have hopt_b : EffectAlgebra.nsmulOpt n₀ (SequentialEffectAlgebra.sprod b a) =
      some (SequentialEffectAlgebra.sprod b c) :=
    SequentialEffectAlgebra.nsmulOpt_eq_some_sprod
      ((EffectAlgebra.nsmulOpt_eq_some ha).trans (congrArg some hac))
  rw [(SequentialEffectAlgebra.seqIndep_iff).mp hab] at hopt_a
  have hsprod_eq : SequentialEffectAlgebra.sprod a c = SequentialEffectAlgebra.sprod b c :=
    Option.some.inj (hopt_a.symm.trans hopt_b)
  exact ha_eq.trans (hsprod_eq.trans hb_eq.symm)

/-! ### Horizontal Sum Counterexample -/

/-- The element `1 / n₀` in `[0, 1]` for `n₀ ≥ 2`. -/
noncomputable def example1Unit (n₀ : ℕ) (hn₀ : 2 ≤ n₀) : unitInterval :=
  ⟨1 / (n₀ : ℝ), Set.mem_Icc.mpr ⟨by positivity,
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n₀)) (by positivity)⟩⟩

/-- Real coercion of `example1Unit n₀ hn₀`. -/
@[simp]
theorem coe_example1Unit (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    (example1Unit n₀ hn₀ : ℝ) = 1 / (n₀ : ℝ) := by rfl

/-- `example1Unit n₀ hn₀` is nonzero for `n₀ ≥ 2`. -/
theorem example1Unit_ne_zero (n₀ : ℕ) (hn₀ : 2 ≤ n₀) : example1Unit n₀ hn₀ ≠ 0 := by
  intro h
  have hv : (1 / (n₀ : ℝ)) = 0 := congrArg Subtype.val h
  have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  exact one_div_ne_zero hn0 hv

/-- `example1Unit n₀ hn₀` is not `1` for `n₀ ≥ 2`. -/
theorem example1Unit_ne_one (n₀ : ℕ) (hn₀ : 2 ≤ n₀) : example1Unit n₀ hn₀ ≠ 1 := by
  intro h
  have hv : (1 / (n₀ : ℝ)) = 1 := congrArg Subtype.val h
  have hn2 : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hlt : (1 / (n₀ : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- Left-summand embedding of `1 / n₀` into `HorizontalSumEA unitInterval unitInterval`. -/
noncomputable def example1A (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    HorizontalSumEA unitInterval unitInterval :=
  HorizontalSumEA.ofLeft (example1Unit n₀ hn₀)

/-- Right-summand embedding of `1 / n₀` into `HorizontalSumEA unitInterval unitInterval`. -/
noncomputable def example1B (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    HorizontalSumEA unitInterval unitInterval :=
  HorizontalSumEA.ofRight (example1Unit n₀ hn₀)

private theorem nsmulOpt_example1A (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    EffectAlgebra.nsmulOpt n₀ (example1A n₀ hn₀) = some 1 := by
  have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  have hmul : (n₀ : ℝ) * (example1Unit n₀ hn₀ : ℝ) = 1 := by
    rw [coe_example1Unit]
    exact mul_one_div_cancel hn0
  have hle : (n₀ : ℝ) * (example1Unit n₀ hn₀ : ℝ) ≤ 1 := le_of_eq hmul
  have hopt := HorizontalSumEA.nsmulOpt_ofLeft_icc_eq_some hle
  have hu :
      (⟨(n₀ : ℝ) * (example1Unit n₀ hn₀ : ℝ),
        ⟨mul_nonneg (Nat.cast_nonneg n₀) (example1Unit n₀ hn₀).2.1, hle⟩⟩ :
        unitInterval) = 1 := Subtype.ext hmul
  rw [hu, HorizontalSumEA.ofLeft_one] at hopt
  exact hopt

private theorem nsmulOpt_example1B (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    EffectAlgebra.nsmulOpt n₀ (example1B n₀ hn₀) = some 1 := by
  have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  have hmul : (n₀ : ℝ) * (example1Unit n₀ hn₀ : ℝ) = 1 := by
    rw [coe_example1Unit]
    exact mul_one_div_cancel hn0
  have hle : (n₀ : ℝ) * (example1Unit n₀ hn₀ : ℝ) ≤ 1 := le_of_eq hmul
  have hopt := HorizontalSumEA.nsmulOpt_ofRight_icc_eq_some hle
  have hu :
      (⟨(n₀ : ℝ) * (example1Unit n₀ hn₀ : ℝ),
        ⟨mul_nonneg (Nat.cast_nonneg n₀) (example1Unit n₀ hn₀).2.1, hle⟩⟩ :
        unitInterval) = 1 := Subtype.ext hmul
  rw [hu, HorizontalSumEA.ofRight_one] at hopt
  exact hopt

private theorem ofLeft_ne_ofRight_self {z : unitInterval} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (HorizontalSumEA.ofLeft z : HorizontalSumEA unitInterval unitInterval) ≠
      HorizontalSumEA.ofRight z := by
  intro heq
  rw [HorizontalSumEA.ofLeft_eq_inl hz0 hz1, HorizontalSumEA.ofRight_eq_inr hz0 hz1] at heq
  cases heq

/-- Explicit witness properties on `HorizontalSumEA unitInterval unitInterval` showing that
`example1A n₀ hn₀` and `example1B n₀ hn₀` have `n₀`-fold sum `1` (which is sharp) while
failing to commute under `SequentialEffectAlgebra.sprod`. -/
theorem example_1_witness (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    (∃ ha : EffectAlgebra.IsNSMulDefined n₀ (example1A n₀ hn₀),
      EffectAlgebra.nsmul n₀ (example1A n₀ hn₀) ha = 1) ∧
    (∃ hb : EffectAlgebra.IsNSMulDefined n₀ (example1B n₀ hn₀),
      EffectAlgebra.nsmul n₀ (example1B n₀ hn₀) hb = 1) ∧
    (1 : HorizontalSumEA unitInterval unitInterval) ∈
      EffectAlgebra.sharpSet (HorizontalSumEA unitInterval unitInterval) ∧
    example1A n₀ hn₀ ≠ example1B n₀ hn₀ ∧
    SequentialEffectAlgebra.sprod (example1A n₀ hn₀) (example1B n₀ hn₀) ≠
      SequentialEffectAlgebra.sprod (example1B n₀ hn₀) (example1A n₀ hn₀) := by
  have hoptA := nsmulOpt_example1A n₀ hn₀
  have hoptB := nsmulOpt_example1B n₀ hn₀
  have ha : EffectAlgebra.IsNSMulDefined n₀ (example1A n₀ hn₀) :=
    (EffectAlgebra.isNSMulDefined_iff_exists).mpr ⟨1, hoptA⟩
  have hb : EffectAlgebra.IsNSMulDefined n₀ (example1B n₀ hn₀) :=
    (EffectAlgebra.isNSMulDefined_iff_exists).mpr ⟨1, hoptB⟩
  have hac : EffectAlgebra.nsmul n₀ (example1A n₀ hn₀) ha = 1 :=
    (EffectAlgebra.nsmul_eq_iff ha).mpr hoptA
  have hbc : EffectAlgebra.nsmul n₀ (example1B n₀ hn₀) hb = 1 :=
    (EffectAlgebra.nsmul_eq_iff hb).mpr hoptB
  have hu1 := example1Unit_ne_one n₀ hn₀
  have hnotseq : SequentialEffectAlgebra.sprod (example1A n₀ hn₀) (example1B n₀ hn₀) ≠
      SequentialEffectAlgebra.sprod (example1B n₀ hn₀) (example1A n₀ hn₀) := by
    rw [example1A, example1B,
      HorizontalSumEA.sprod_ofLeft_ofRight hu1 (example1Unit n₀ hn₀),
      HorizontalSumEA.sprod_ofRight_ofLeft hu1 (example1Unit n₀ hn₀)]
    have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
    have hmul0 : SequentialEffectAlgebra.sprod (example1Unit n₀ hn₀) (example1Unit n₀ hn₀) ≠ 0 := by
      intro h
      have hv : (1 / (n₀ : ℝ)) * (1 / (n₀ : ℝ)) = 0 := by
        simpa only [SequentialEffectAlgebra.coe_sprod_icc, coe_example1Unit,
          Set.Icc.coe_zero] using congrArg Subtype.val h
      exact mul_ne_zero (one_div_ne_zero hn0) (one_div_ne_zero hn0) hv
    have hmul1 : SequentialEffectAlgebra.sprod (example1Unit n₀ hn₀) (example1Unit n₀ hn₀) ≠ 1 := by
      intro h
      have hv : (1 / (n₀ : ℝ)) * (1 / (n₀ : ℝ)) = 1 := by
        simpa only [SequentialEffectAlgebra.coe_sprod_icc, coe_example1Unit,
          Set.Icc.coe_one] using congrArg Subtype.val h
      have hn2 : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
      have h1 : (1 / (n₀ : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h2 : (1 / (n₀ : ℝ)) * (1 / (n₀ : ℝ)) ≤ (1 / 2) * (1 / 2) := by
        gcongr
      linarith
    exact ofLeft_ne_ofRight_self hmul0 hmul1
  refine ⟨⟨ha, hac⟩, ⟨hb, hbc⟩,
    (EffectAlgebra.mem_sharpSet_iff).mpr EffectAlgebra.isSharp_one,
    fun heq ↦ hnotseq (by rw [heq]), hnotseq⟩

/-- Sequential independence cannot be dropped from the uniqueness of `n₀`-th partial multiples
for any `n₀ ≥ 2`. -/
theorem example_1 (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    ∃ (E : Type) (_ : SequentialEffectAlgebra E) (a b : E)
      (ha : EffectAlgebra.IsNSMulDefined n₀ a) (hb : EffectAlgebra.IsNSMulDefined n₀ b),
      EffectAlgebra.nsmul n₀ a ha = 1 ∧ EffectAlgebra.nsmul n₀ b hb = 1 ∧
      (1 : E) ∈ EffectAlgebra.sharpSet E ∧ a ≠ b ∧
      ¬ SequentialEffectAlgebra.SeqIndep a b := by
  obtain ⟨⟨ha, hac⟩, ⟨hb, hbc⟩, hsharp, hne, hnotseq⟩ := example_1_witness n₀ hn₀
  exact ⟨HorizontalSumEA unitInterval unitInterval, inferInstance,
    example1A n₀ hn₀, example1B n₀ hn₀, ha, hb, hac, hbc, hsharp, hne,
    fun hind ↦ hnotseq ((SequentialEffectAlgebra.seqIndep_iff).mp hind)⟩

/-- Joint non-vacuity witness showing that for every `n₀ ≥ 2`, `example1A n₀ hn₀` is a nontrivial
element satisfying the `n₀`-th partial multiple, sharpness, and sequential-independence hypotheses
with `b = a` and `c = 1`. -/
theorem theorem_3_nonvacuous (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    let a : HorizontalSumEA unitInterval unitInterval := example1A n₀ hn₀
    a ≠ 0 ∧ a ≠ 1 ∧
      ∃ ha : EffectAlgebra.IsNSMulDefined n₀ a,
        EffectAlgebra.nsmul n₀ a ha = 1 ∧
        (1 : HorizontalSumEA unitInterval unitInterval) ∈
          EffectAlgebra.sharpSet (HorizontalSumEA unitInterval unitInterval) ∧
        SequentialEffectAlgebra.SeqIndep a a := by
  obtain ⟨⟨ha, hac⟩, _, hsharp, _, _⟩ := example_1_witness n₀ hn₀
  have ha0 : example1A n₀ hn₀ ≠ 0 := fun h ↦
    example1Unit_ne_zero n₀ hn₀
      (HorizontalSumEA.ofLeft_injective (h.trans HorizontalSumEA.ofLeft_zero.symm))
  have ha1 : example1A n₀ hn₀ ≠ 1 := fun h ↦
    example1Unit_ne_one n₀ hn₀
      (HorizontalSumEA.ofLeft_injective (h.trans HorizontalSumEA.ofLeft_one.symm))
  exact ⟨ha0, ha1, ha, hac, hsharp, SequentialEffectAlgebra.seqIndep_refl _⟩

/-! ### Unsharp Counterexample (`Example2SEA`) -/

private theorem nsmulOpt_a_one_zero (n₀ : ℕ) (hn₀ : 2 ≤ n₀) (k : ℕ) (hk : 1 ≤ k) :
    EffectAlgebra.nsmulOpt k (.a 1 0 (Nat.zero_le _) (by decide) : Example2SEA n₀ hn₀) =
      some (.a k 0 (Nat.zero_le _)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | j
    · rw [EffectAlgebra.nsmulOpt_one]
    · rw [EffectAlgebra.nsmulOpt_succ, ih (by omega), Option.bind_some,
        Example2SEA.oadd_eq, Example2SEA.oadd_a_a_of_lt _ _ _ _ (by omega)]

private theorem nsmulOpt_a_zero_one (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ n₀ - 1) :
    EffectAlgebra.nsmulOpt k (.a 0 1 (by omega) (by decide) : Example2SEA n₀ hn₀) =
      some (.a 0 k (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | j
    · rw [EffectAlgebra.nsmulOpt_one]
    · have hlt : j + 1 + 1 < n₀ := by omega
      rw [EffectAlgebra.nsmulOpt_succ, ih (by omega) (by omega), Option.bind_some,
        Example2SEA.oadd_eq, Example2SEA.oadd_a_a_of_lt _ _ _ _ hlt]

/-- Explicit witness properties on `Example2SEA n₀ hn₀` showing that `a = a_{1,0}` and
`b = a_{0,1}` are sequentially independent with `n₀ • a = a_{n₀, 0} = n₀ • b`, while `a ≠ b` and
`a_{n₀, 0}` is not sharp. -/
theorem example_2_witness (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    let a : Example2SEA n₀ hn₀ := .a 1 0 (Nat.zero_le _) (by decide)
    let b : Example2SEA n₀ hn₀ := .a 0 1 (by omega) (by decide)
    let c : Example2SEA n₀ hn₀ := .a n₀ 0 (Nat.zero_le _)
      (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)
    (∃ ha : EffectAlgebra.IsNSMulDefined n₀ a, EffectAlgebra.nsmul n₀ a ha = c) ∧
    (∃ hb1 : EffectAlgebra.IsNSMulDefined (n₀ - 1) b,
      EffectAlgebra.nsmul (n₀ - 1) b hb1 =
        Example2SEA.a 0 (n₀ - 1) le_rfl
          (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)) ∧
    (∃ hb : EffectAlgebra.IsNSMulDefined n₀ b, EffectAlgebra.nsmul n₀ b hb = c) ∧
    SequentialEffectAlgebra.SeqIndep a b ∧
    a ≠ b ∧
    SequentialEffectAlgebra.sprod c c = 0 ∧
    c ∉ EffectAlgebra.sharpSet (Example2SEA n₀ hn₀) := by
  intro a b c
  have hopt_a : EffectAlgebra.nsmulOpt n₀ a = some c :=
    nsmulOpt_a_one_zero n₀ hn₀ n₀ (by omega)
  have ha : EffectAlgebra.IsNSMulDefined n₀ a :=
    (EffectAlgebra.isNSMulDefined_iff_exists).mpr ⟨c, hopt_a⟩
  have hac : EffectAlgebra.nsmul n₀ a ha = c :=
    (EffectAlgebra.nsmul_eq_iff ha).mpr hopt_a
  let b1 : Example2SEA n₀ hn₀ := Example2SEA.a 0 (n₀ - 1) le_rfl
    (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)
  have hopt_b1 : EffectAlgebra.nsmulOpt (n₀ - 1) b = some b1 :=
    nsmulOpt_a_zero_one n₀ hn₀ (n₀ - 1) (by omega) le_rfl
  have hb1 : EffectAlgebra.IsNSMulDefined (n₀ - 1) b :=
    (EffectAlgebra.isNSMulDefined_iff_exists).mpr ⟨b1, hopt_b1⟩
  have hb1c : EffectAlgebra.nsmul (n₀ - 1) b hb1 = b1 :=
    (EffectAlgebra.nsmul_eq_iff hb1).mpr hopt_b1
  have hopt_b : EffectAlgebra.nsmulOpt n₀ b = some c := by
    have hge : n₀ ≤ (n₀ - 1) + 1 := by omega
    have hcast : EffectAlgebra.nsmulOpt n₀ b = EffectAlgebra.nsmulOpt ((n₀ - 1) + 1) b :=
      congrArg (fun k ↦ EffectAlgebra.nsmulOpt k b) (by omega)
    rw [hcast, EffectAlgebra.nsmulOpt_succ, hopt_b1, Option.bind_some,
      Example2SEA.oadd_eq, Example2SEA.oadd_a_a_of_le _ _ _ _ hge]
    congr 2
    · omega
    · omega
  have hb : EffectAlgebra.IsNSMulDefined n₀ b :=
    (EffectAlgebra.isNSMulDefined_iff_exists).mpr ⟨c, hopt_b⟩
  have hbc : EffectAlgebra.nsmul n₀ b hb = c :=
    (EffectAlgebra.nsmul_eq_iff hb).mpr hopt_b
  have hab : SequentialEffectAlgebra.SeqIndep a b :=
    Example2SEA.seqIndep_all a b
  have hne : a ≠ b := by
    intro h
    have h10 : (1 : ℕ) = 0 := (Example2SEA.a.inj h).1
    omega
  have hcc : SequentialEffectAlgebra.sprod c c = 0 := by
    rw [Example2SEA.sprod_eq, Example2SEA.sprod_a_a_cons, Example2SEA.zero_eq]
  have hc_not_sharp : c ∉ EffectAlgebra.sharpSet (Example2SEA n₀ hn₀) := by
    rw [EffectAlgebra.mem_sharpSet_iff, SequentialEffectAlgebra.isSharp_iff_sq_eq_self,
      SequentialEffectAlgebra.sq_def, hcc]
    intro h
    rw [Example2SEA.zero_eq] at h
    dsimp only [c] at h
    cases h
  exact ⟨⟨ha, hac⟩, ⟨hb1, hb1c⟩, ⟨hb, hbc⟩, hab, hne, hcc, hc_not_sharp⟩

/-- Sharpness of the common multiple `c` cannot be dropped from the uniqueness of `n₀`-th
partial multiples for any `n₀ ≥ 2`. -/
theorem example_2 (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    ∃ (E : Type) (_ : SequentialEffectAlgebra E) (a b c : E)
      (ha : EffectAlgebra.IsNSMulDefined n₀ a) (hb : EffectAlgebra.IsNSMulDefined n₀ b),
      EffectAlgebra.nsmul n₀ a ha = c ∧ EffectAlgebra.nsmul n₀ b hb = c ∧
      SequentialEffectAlgebra.SeqIndep a b ∧ a ≠ b ∧
      c ∉ EffectAlgebra.sharpSet E := by
  obtain ⟨⟨ha, hac⟩, _, ⟨hb, hbc⟩, hab, hne, _, hc_not_sharp⟩ := example_2_witness n₀ hn₀
  exact ⟨Example2SEA n₀ hn₀, inferInstance,
    .a 1 0 (Nat.zero_le _) (by decide),
    .a 0 1 (by omega) (by decide),
    .a n₀ 0 (Nat.zero_le _)
      (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega),
    ha, hb, hac, hbc, hab, hne, hc_not_sharp⟩

end Papers.arxiv_0903_5116

end
