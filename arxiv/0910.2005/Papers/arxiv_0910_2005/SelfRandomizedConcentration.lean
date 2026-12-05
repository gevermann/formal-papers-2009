module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_0910_2005.SelfRandomizedCode

/-!
# Section III: Self-Randomized Modulation Codes — Concentration and Asymptotic Optimality

Formalizes the concentration bounds, finite-$q$ and super-polynomial $1 - o(q^{-d})$ capacity
guarantees (Theorem 1), storage efficiency limit (Remark 2), and group-theoretic cell-count
impossibility analysis (Remark 4) of Section III (*Self-randomized Modulation Codes*) of Fan Zhang
and Henry D. Pfister, *Modulation Codes for Flash Memory Based on Load-Balancing Theory*
(`arXiv:0910.2005v1`).
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Theorem 1: Bounded Differences and McDiarmid Concentration of Cell Loads -/

/-- The real-valued charge level (load) of cell $j \in \mathrm{Fin}\,n$ after $m$ rewrites of
`selfRandEncode` driven by input sequence $\omega : \mathrm{Fin}\,m \to \mathrm{ZMod}\,n$. -/
def trajCellLoad {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n) (ω : Fin m → ZMod n) : ℝ :=
  (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m j : ℝ)

theorem trajCellLoad_eq_sum {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n) (ω : Fin m → ZMod n) :
    trajCellLoad m j ω =
      ∑ t ∈ Finset.range m,
        if closedFormWriteCell (extendInputs ω) t = j then (1 : ℝ) else 0 := by
  unfold trajCellLoad; rw [stateTrajectory_selfRand_apply]; push_cast; rfl

private theorem closedFormWriteCell_extendInputs_eq_of_ne {n m : ℕ} [NeZero n]
    (i : Fin m) {ω ω' : Fin m → ZMod n} (hω : ∀ k : Fin m, k ≠ i → ω k = ω' k)
    {t : ℕ} (ht : t < m) (hti : t ≠ i.val) (hti1 : t ≠ i.val + 1) :
    closedFormWriteCell (extendInputs ω) t = closedFormWriteCell (extendInputs ω') t := by
  apply Fin.ext
  rw [val_closedFormWriteCell, val_closedFormWriteCell]
  have hcur : extendInputs ω t = extendInputs ω' t := by
    rw [extendInputs_of_lt ω ht, extendInputs_of_lt ω' ht]
    exact hω ⟨t, ht⟩ (fun h ↦ hti (congrArg Fin.val h))
  have hprev : prevInput (extendInputs ω) t = prevInput (extendInputs ω') t := by
    cases t with
    | zero => rfl
    | succ s =>
      have hs : s < m := Nat.lt_of_succ_lt ht
      rw [prevInput_succ, prevInput_succ, extendInputs_of_lt ω hs, extendInputs_of_lt ω' hs]
      have hne : (⟨s, hs⟩ : Fin m) ≠ i := fun h ↦ by
        have hval : s = i.val := congrArg Fin.val h; omega
      exact hω ⟨s, hs⟩ hne
  rw [hcur, hprev]

private theorem abs_ite_one_zero_sub_le (P Q : Prop) [Decidable P] [Decidable Q] :
    |(if P then (1 : ℝ) else 0) - (if Q then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

/-- **Bounded-differences property of the exact trajectory cell load `trajCellLoad`.**
Because changing input coordinate $\omega(i)$ at time $i$ affects only $\Delta x_i = x_i - x_{i-1}$
and $\Delta x_{i+1} = x_{i+1} - x_i$, altering a single input symbol $\omega(i)$ changes the charge
level of any cell $j$ after $m$ steps by at most $2$. -/
theorem hasBoundedDifferences_trajCellLoad {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n) :
    HasBoundedDifferences (trajCellLoad m j) (fun _ : Fin m ↦ (2 : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro i ω ω' hω
  simp_rw [trajCellLoad_eq_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ t ∈ Finset.range m,
      |(if closedFormWriteCell (extendInputs ω) t = j then (1 : ℝ) else 0) -
        (if closedFormWriteCell (extendInputs ω') t = j then (1 : ℝ) else 0)| ≤
        (if t = i.val then (1 : ℝ) else 0) + (if t = i.val + 1 then (1 : ℝ) else 0) := by
    intro t ht
    by_cases hti : t = i.val
    · subst hti
      have h1 := abs_ite_one_zero_sub_le
        (closedFormWriteCell (extendInputs ω) i.val = j)
        (closedFormWriteCell (extendInputs ω') i.val = j)
      have h2 : (0 : ℝ) ≤ if i.val = i.val + 1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      simp only [↓reduceIte]; linarith
    · by_cases hti1 : t = i.val + 1
      · subst hti1
        have h1 := abs_ite_one_zero_sub_le
          (closedFormWriteCell (extendInputs ω) (i.val + 1) = j)
          (closedFormWriteCell (extendInputs ω') (i.val + 1) = j)
        simp only [hti, ↓reduceIte, zero_add]; exact h1
      · rw [closedFormWriteCell_extendInputs_eq_of_ne i hω (Finset.mem_range.mp ht) hti hti1]
        simp [hti, hti1]
  have hsum_le : ∀ a : ℕ, (∑ t ∈ Finset.range m, if t = a then (1 : ℝ) else 0) ≤ 1 := fun a ↦ by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  calc
    |∑ t ∈ Finset.range m,
        ((if closedFormWriteCell (extendInputs ω) t = j then (1 : ℝ) else 0) -
          (if closedFormWriteCell (extendInputs ω') t = j then (1 : ℝ) else 0))|
      ≤ ∑ t ∈ Finset.range m,
          |(if closedFormWriteCell (extendInputs ω) t = j then (1 : ℝ) else 0) -
            (if closedFormWriteCell (extendInputs ω') t = j then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range m,
          ((if t = i.val then (1 : ℝ) else 0) + (if t = i.val + 1 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.range m, if t = i.val then (1 : ℝ) else 0) +
          (∑ t ∈ Finset.range m, if t = i.val + 1 then (1 : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (hsum_le i.val) (hsum_le (i.val + 1))
    _ = 2 := by ring

theorem measurable_trajCellLoad {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n) :
    Measurable (trajCellLoad m j) := Measurable.of_discrete

/-- **McDiarmid exponential upper-tail bound for the exact trajectory cell load `trajCellLoad`.**
Under any product probability measure $\bigotimes_{t=0}^{m-1} \mu_t$ on $\mathrm{Fin}\,m \to
\mathrm{ZMod}\,n$ (including i.i.d. inputs $\mu_t = \mu$ with arbitrary distribution $p_X$), for
every cell $j \in \mathrm{Fin}\,n$ and deviation $\varepsilon \ge 0$,
$\Pr(\bar{s}_m(j) - \mathbb{E}[\bar{s}_m(j)] \ge \varepsilon) \le \exp(-\varepsilon^2 / (2m))$. -/
theorem measureReal_trajCellLoad_sub_integral_ge {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n)
    (μ : Fin m → Measure (ZMod n)) [∀ t, IsProbabilityMeasure (μ t)] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real
        {ω | ε ≤ trajCellLoad m j ω - ∫ ω', trajCellLoad m j ω' ∂Measure.pi μ} ≤
      Real.exp (-ε ^ 2 / (2 * (m : ℝ))) := by
  have hbd := (hasBoundedDifferences_trajCellLoad m j).measureReal_sub_integral_ge_le μ
    (measurable_trajCellLoad m j) hε
  refine hbd.trans_eq ?_; congr 1
  have hsum : (∑ _ : Fin m, (2 : ℝ) ^ 2) = 4 * (m : ℝ) := by simp; ring
  rw [hsum]
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · field_simp [hm]; ring

/-- For any number of rewrites $0 < m \le n q$ and $\varepsilon \ge 0$, the upper-tail probability
for cell $j$ is bounded above by $\exp(-\varepsilon^2 / (2 n q))$. -/
theorem measureReal_trajCellLoad_sub_integral_ge_le_of_le_mul {n q m : ℕ} [NeZero n]
    (hm_pos : 0 < m) (hm_le : m ≤ n * q) (j : Fin n)
    (μ : Fin m → Measure (ZMod n)) [∀ t, IsProbabilityMeasure (μ t)] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real
        {ω | ε ≤ trajCellLoad m j ω - ∫ ω', trajCellLoad m j ω' ∂Measure.pi μ} ≤
      Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (q : ℝ))) := by
  refine (measureReal_trajCellLoad_sub_integral_ge m j μ hε).trans (Real.exp_le_exp.mpr ?_)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hnq_le : (2 : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) * (q : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) * (q : ℝ) := by exact_mod_cast hm_le
    linarith
  have hdiv : ε ^ 2 / (2 * (n : ℝ) * (q : ℝ)) ≤ ε ^ 2 / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hnq_le
  rw [neg_div, neg_div]; linarith

/-- Independent-step cell load model (Theorem 1 proof sketch, lines 413–419), where the step
offsets $\xi_t \in \mathbb{Z}_n$ are independent coordinates and cell $j$ is incremented at step
$t$ whenever $\xi_t + (t + 1) \equiv j \pmod n$. -/
def cycleCellLoad {n : ℕ} (m : ℕ) (j : ZMod n) (ξ : Fin m → ZMod n) : ℝ :=
  ∑ t : Fin m, if ξ t + ((t.val + 1 : ℕ) : ZMod n) = j then (1 : ℝ) else 0

/-- In the independent-step model, `cycleCellLoad m j` is a separable coordinate sum with
bounded-difference constants $c_t = 1$. -/
theorem hasBoundedDifferences_cycleCellLoad {n : ℕ} (m : ℕ) (j : ZMod n) :
    HasBoundedDifferences (cycleCellLoad m j) (fun _ : Fin m ↦ (1 : ℝ)) :=
  hasBoundedDifferences_sum_coord (α := fun _ : Fin m ↦ ZMod n)
    (g := fun t y ↦ if y + ((t.val + 1 : ℕ) : ZMod n) = j then (1 : ℝ) else 0)
    fun _ _ _ ↦ abs_ite_one_zero_sub_le _ _

theorem measurable_cycleCellLoad {n : ℕ} [NeZero n] (m : ℕ) (j : ZMod n) :
    Measurable (cycleCellLoad m j) := Measurable.of_discrete

/-- **Chernoff/McDiarmid concentration bound for the independent-step cell load `cycleCellLoad`.**
With bounded-difference constants $c_t = 1$, for every $\varepsilon \ge 0$,
$\Pr(\mathrm{cycleCellLoad}\,m\,j - \mathbb{E}[\mathrm{cycleCellLoad}\,m\,j] \ge \varepsilon)
\le \exp(-2\varepsilon^2 / m)$. -/
theorem measureReal_cycleCellLoad_sub_integral_ge {n : ℕ} [NeZero n] (m : ℕ) (j : ZMod n)
    (μ : Fin m → Measure (ZMod n)) [∀ t, IsProbabilityMeasure (μ t)] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real
        {ξ | ε ≤ cycleCellLoad m j ξ - ∫ ξ', cycleCellLoad m j ξ' ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 / (m : ℝ)) := by
  simpa using (hasBoundedDifferences_cycleCellLoad m j).measureReal_sub_integral_ge_le μ
    (measurable_cycleCellLoad m j) hε

/-! ### Theorem 1: Super-Polynomial Tail Decay and Asymptotic Optimality as $q \to \infty$ -/

/-- The union-bound failure probability upper bound
$n \exp\!\bigl(-\frac{(q^{2/3}/2)^2}{2 n q}\bigr) = n \exp\!\bigl(-\frac{q^{1/3}}{8 n}\bigr)$
across all $n$ cells for a deviation of $\varepsilon = \frac{1}{2} q^{2/3}$ over $m \le n q$
rewrites in Theorem 1. -/
noncomputable def selfRandFailureBound (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) * Real.exp (-q ^ (1 / 3 : ℝ) / (8 * (n : ℝ)))

/-- For $q > 0$ and $n > 0$, substituting deviation $\varepsilon = q^{2/3} / 2$ into the
McDiarmid union bound $n \exp(-\varepsilon^2 / (2 n q))$ yields `selfRandFailureBound n q`
$= n \exp(-q^{1/3} / (8 n))$. -/
theorem union_mcdiarmid_bound_eq_selfRandFailureBound {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) :
    (n : ℝ) * Real.exp (-(q ^ (2 / 3 : ℝ) / 2) ^ 2 / (2 * (n : ℝ) * q)) =
      selfRandFailureBound n q := by
  unfold selfRandFailureBound; congr 2
  have hpow : (q ^ (2 / 3 : ℝ)) ^ 2 = q ^ (1 / 3 : ℝ) * q := by
    calc (q ^ (2 / 3 : ℝ)) ^ 2
        = q ^ ((2 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [sq, ← Real.rpow_add hq]
      _ = q ^ ((1 / 3 : ℝ) + 1) := by ring_nf
      _ = q ^ (1 / 3 : ℝ) * q := by rw [Real.rpow_add hq, Real.rpow_one]
  have hsq : (q ^ (2 / 3 : ℝ) / 2) ^ 2 = q ^ (1 / 3 : ℝ) * q / 4 := by rw [div_pow, hpow]; ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hq0 : q ≠ 0 := ne_of_gt hq
  rw [hsq]; field_simp [hn0, hq0]; ring

/-- **Super-polynomial $o(q^{-d})$ decay of the Theorem 1 failure probability bound.**
For every degree $d \in \mathbb{N}$ and $n > 0$,
$q^d \cdot n \exp(-q^{1/3} / (8 n)) \to 0$ as $q \to \infty$ (formalizing the claim in the proof
of Theorem 1, line 419, that the success probability is larger than $1 - 1/\mathrm{poly}(q)$). -/
theorem tendsto_rpow_mul_selfRandFailureBound_atTop_zero {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Tendsto (fun q : ℝ ↦ q ^ d * selfRandFailureBound n q) atTop (nhds 0) := by
  have hb : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (d : ℝ)) (1 / (8 * (n : ℝ))) hb
  have hcube : Tendsto (fun q : ℝ ↦ q ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  have hcomp := (hbase.comp hcube).const_mul (n : ℝ)
  rw [mul_zero] at hcomp; refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  dsimp [Function.comp, selfRandFailureBound]
  have hpow : (q ^ (1 / 3 : ℝ)) ^ (3 * (d : ℝ)) = q ^ d := by
    rw [← Real.rpow_mul (le_of_lt hq)]
    have hexp : (1 / 3 : ℝ) * (3 * (d : ℝ)) = (d : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hexp_arg : -(1 / (8 * (n : ℝ))) * q ^ (1 / 3 : ℝ) =
      -q ^ (1 / 3 : ℝ) / (8 * (n : ℝ)) := by ring
  rw [hpow, hexp_arg]; ring

/-- The union-bound failure probability `selfRandFailureBound n q` converges to $0$ as
$q \to \infty$. -/
theorem tendsto_selfRandFailureBound_atTop_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (selfRandFailureBound n) atTop (nhds 0) := by
  simpa using tendsto_rpow_mul_selfRandFailureBound_atTop_zero hn 0

/-- Target number of rewrites $n(q - q^{2/3})$ achieved with high probability in Theorem 1. -/
noncomputable def selfRandRewriteTarget (n : ℕ) (q : ℝ) : ℝ := (n : ℝ) * (q - q ^ (2 / 3 : ℝ))

/-- **Theorem 1 asymptotic optimality of the self-randomized modulation code.**
For any $n > 0$ (in particular $n = l^k$), the ratio of the guaranteed rewrite count
$n(q - q^{2/3})$ to the physical maximum $n(q - 1)$ converges to $1$ as $q \to \infty$. -/
theorem tendsto_selfRand_rewrite_ratio_atTop_one {n : ℕ} (hn : 0 < n) :
    Tendsto (fun q : ℝ ↦ selfRandRewriteTarget n q / ((n : ℝ) * (q - 1))) atTop (nhds 1) := by
  have hnum : Tendsto (fun q : ℝ ↦ 1 - q ^ (-(1 / 3 : ℝ))) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3))
  have hden : Tendsto (fun q : ℝ ↦ 1 - q⁻¹) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at hnum hden
  have hdiv : Tendsto (fun q : ℝ ↦ (1 - q ^ (-(1 / 3 : ℝ))) / (1 - q⁻¹)) atTop (nhds (1 / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hrpow : q * q ^ (-(1 / 3 : ℝ)) = q ^ (2 / 3 : ℝ) := by
    calc q * q ^ (-(1 / 3 : ℝ))
        = q ^ (1 : ℝ) * q ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = q ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := (Real.rpow_add hq0 _ _).symm
      _ = q ^ (2 / 3 : ℝ) := by ring_nf
  unfold selfRandRewriteTarget
  have hnum_eq : (n : ℝ) * (q - q ^ (2 / 3 : ℝ)) =
      ((n : ℝ) * q) * (1 - q ^ (-(1 / 3 : ℝ))) := by rw [← hrpow]; ring
  have hden_eq : (n : ℝ) * (q - 1) = ((n : ℝ) * q) * (1 - q⁻¹) := by
    have : q * q⁻¹ = 1 := mul_inv_cancel₀ hq_ne
    calc (n : ℝ) * (q - 1) = (n : ℝ) * (q - q * q⁻¹) := by rw [this]
      _ = ((n : ℝ) * q) * (1 - q⁻¹) := by ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (mul_ne_zero hn0 hq_ne)]

/-- Discrete-parameter version of Theorem 1 asymptotic optimality over integer cell capacity
levels $q \in \mathbb{N}$ as $q \to \infty$. -/
theorem tendsto_selfRand_nat_rewrite_ratio_atTop_one {n : ℕ} (hn : 0 < n) :
    Tendsto (fun q : ℕ ↦ selfRandRewriteTarget n (q : ℝ) / ((n : ℝ) * ((q : ℝ) - 1)))
      atTop (nhds 1) :=
  (tendsto_selfRand_rewrite_ratio_atTop_one hn).comp tendsto_natCast_atTop_atTop

/-! ### Theorem 1: End-to-End High-Probability Rewrite Guarantee and Asymptotic Optimality -/

/-- Exact pair-difference probability under an i.i.d. product measure on $\mathrm{ZMod}\,n$:
for any two distinct time indices $i_1 \ne i_2$ and any $\delta \in \mathbb{Z}_n$,
$\Pr(\omega(i_2) - \omega(i_1) = \delta) = \mathrm{diffPMF}\,p\,\delta$, where $p(u) =
  \nu(\{u\})$. -/
theorem measureReal_sub_eq_diffPMF {n m : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν]
    {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂) (δ : ZMod n) :
    (Measure.pi fun _ : Fin m ↦ ν).real {ω : Fin m → ZMod n | ω i₂ - ω i₁ = δ} =
      diffPMF (fun u ↦ ν.real {u}) δ := by
  let S : ZMod n → Set (Fin m → ZMod n) := fun u ↦
    Set.pi Set.univ fun k : Fin m ↦
      if k = i₁ then {u} else if k = i₂ then {u + δ} else Set.univ
  have hset : {ω : Fin m → ZMod n | ω i₂ - ω i₁ = δ} =
      ⋃ u ∈ (Finset.univ : Finset (ZMod n)), S u := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, S,
      Set.mem_pi]
    constructor
    · intro h
      refine ⟨ω i₁, fun k _ ↦ ?_⟩
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; change ω k = ω i₁ + δ; rw [← h]; ring
      · trivial
    · rintro ⟨u, hu⟩
      have h1 : ω i₁ = u := by simpa using hu i₁ trivial
      have h2 : ω i₂ = u + δ := by simpa [hi.symm] using hu i₂ trivial
      rw [h1, h2]; ring
  have hdisj : ((Finset.univ : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint S := by
    intro u _ v _ huv
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωu hωv
    have hu : ω i₁ = u := by simpa [S] using hωu i₁ trivial
    have hv : ω i₁ = v := by simpa [S] using hωv i₁ trivial
    exact huv (hu.symm.trans hv)
  have hmeas : ∀ u ∈ (Finset.univ : Finset (ZMod n)), MeasurableSet (S u) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hpi : ∀ u : ZMod n, (Measure.pi fun _ : Fin m ↦ ν) (S u) = ν {u} * ν {u + δ} := by
    intro u
    rw [Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi2_mem]
    have hrest : (∏ k ∈ (Finset.univ.erase i₁).erase i₂,
        ν (if k = i₁ then {u} else if k = i₂ then {u + δ} else Set.univ)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2, measure_univ]
    simp only [↓reduceIte, hi.symm, hrest, mul_one]
  rw [measureReal_def, hset, measure_biUnion_finset hdisj hmeas]
  simp_rw [hpi]
  rw [ENNReal.toReal_sum fun u _ ↦
    ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _)]
  rw [diffPMF_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_mul]; rfl

private theorem integrable_and_integral_finset_sum_traj {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private theorem integral_finset_sum_traj {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ :=
  (integrable_and_integral_finset_sum_traj μ s f hf).2

private theorem sum_measureReal_singleton_zmod {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] :
    ∑ u : ZMod n, ν.real {u} = 1 := by
  have huniv : (Set.univ : Set (ZMod n)) =
      ⋃ u ∈ (Finset.univ : Finset (ZMod n)), ({u} : Set (ZMod n)) := by
    ext x; simp
  have hdisj : ((Finset.univ : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint
      (fun u : ZMod n ↦ ({u} : Set (ZMod n))) := by
    intro u _ v _ huv; exact Set.disjoint_singleton.mpr huv
  have hmeas : ∀ u ∈ (Finset.univ : Finset (ZMod n)), MeasurableSet ({u} : Set (ZMod n)) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hsum : ν Set.univ = ∑ u : ZMod n, ν {u} := by
    rw [huniv, measure_biUnion_finset hdisj hmeas]
  have hreal := congrArg ENNReal.toReal hsum
  rw [measure_univ, ENNReal.toReal_one,
    ENNReal.toReal_sum fun u _ ↦ measure_ne_top ν _] at hreal
  simpa [measureReal_def] using hreal.symm

private theorem closedFormWriteCell_extendInputs_succ_eq_iff {n m' : ℕ} [NeZero n]
    (ω : Fin (m' + 1) → ZMod n) {s : ℕ} (hs : s < m') (j : Fin n) :
    closedFormWriteCell (extendInputs ω) (s + 1) = j ↔
      ω ⟨s + 1, Nat.succ_lt_succ hs⟩ - ω ⟨s, Nat.lt_succ_of_lt hs⟩ =
        ((j : ℕ) : ZMod n) - ((s + 2 : ℕ) : ZMod n) := by
  have hs1 : s + 1 < m' + 1 := Nat.succ_lt_succ hs
  have hs0 : s < m' + 1 := Nat.lt_succ_of_lt hs
  have hext1 : extendInputs ω (s + 1) = ω ⟨s + 1, hs1⟩ := extendInputs_of_lt ω hs1
  have hext0 : extendInputs ω s = ω ⟨s, hs0⟩ := extendInputs_of_lt ω hs0
  constructor
  · intro h
    have hval : (ω ⟨s + 1, hs1⟩ - ω ⟨s, hs0⟩ + ((s + 2 : ℕ) : ZMod n)).val = j.val := by
      have h' := congrArg Fin.val h
      rw [val_closedFormWriteCell, prevInput_succ, hext1, hext0] at h'
      exact h'
    have hcast : ω ⟨s + 1, hs1⟩ - ω ⟨s, hs0⟩ + ((s + 2 : ℕ) : ZMod n) =
        ((j : ℕ) : ZMod n) := by
      rw [← ZMod.natCast_zmod_val (ω ⟨s + 1, hs1⟩ - ω ⟨s, hs0⟩ + ((s + 2 : ℕ) : ZMod n)), hval]
    exact eq_sub_of_add_eq hcast
  · intro h
    apply Fin.ext
    have hadd : ω ⟨s + 1, hs1⟩ - ω ⟨s, hs0⟩ + ((s + 2 : ℕ) : ZMod n) =
        ((j : ℕ) : ZMod n) := add_eq_of_eq_sub h
    rw [val_closedFormWriteCell, prevInput_succ, hext1, hext0, hadd, ZMod.val_natCast,
      Nat.mod_eq_of_lt j.isLt]

private theorem sum_range_mul_shift_pmf_eq {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∑ x : ZMod n, p x = 1) (j : ZMod n) (K : ℕ) :
    (∑ s ∈ Finset.range (K * n), p (j - ((s + 2 : ℕ) : ZMod n))) = (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hblock : (∑ k ∈ Finset.range n, p (j - ((K * n + k + 2 : ℕ) : ZMod n))) = 1 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ p (j - ((K * n + k + 2 : ℕ) : ZMod n))) n]
      have hcong : (∑ k : Fin n, p (j - ((K * n + k.val + 2 : ℕ) : ZMod n))) =
          ∑ k : Fin n, p (j - (((K * n + 1) + k.val + 1 : ℕ) : ZMod n)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnat : K * n + k.val + 2 = (K * n + 1) + k.val + 1 := by omega
        rw [hnat]
      rw [hcong, sum_cycle_shift_pmf_eq_one hp (K * n + 1) j]
    rw [hblock]; push_cast; rfl

/-- **Universal expectation bound for the trajectory cell load under arbitrary i.i.d. inputs.**
For any $n > 0$, any probability measure $\nu$ on $\mathbb{Z}_n$, any rewrite count $m \in
\mathbb{N}$, and any cell $j \in \mathrm{Fin}\,n$, the expected load of cell $j$ after $m$
rewrites under the i.i.d. product measure $\nu^{\otimes m}$ satisfies
$\mathbb{E}[\bar{s}_m(j)] \le \frac{m}{n} + 2$. -/
theorem integral_trajCellLoad_le {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] (m : ℕ) (j : Fin n) :
    ∫ ω, trajCellLoad m j ω ∂(Measure.pi fun _ : Fin m ↦ ν) ≤ (m : ℝ) / (n : ℝ) + 2 := by
  let π : Measure (Fin m → ZMod n) := Measure.pi fun _ : Fin m ↦ ν
  cases m with
  | zero =>
    simp [trajCellLoad_eq_sum]
  | succ m' =>
    have hsum_int : ∫ ω, trajCellLoad (m' + 1) j ω ∂π =
        ∑ t ∈ Finset.range (m' + 1),
          π.real {ω : Fin (m' + 1) → ZMod n | closedFormWriteCell (extendInputs ω) t = j} := by
      simp_rw [trajCellLoad_eq_sum]
      rw [integral_finset_sum_traj π (Finset.range (m' + 1)) _
        (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hind : (fun ω : Fin (m' + 1) → ZMod n ↦
            if closedFormWriteCell (extendInputs ω) t = j then (1 : ℝ) else 0) =
          Set.indicator
            {ω : Fin (m' + 1) → ZMod n | closedFormWriteCell (extendInputs ω) t = j}
            (1 : (Fin (m' + 1) → ZMod n) → ℝ) := by
        ext ω; simp [Set.indicator]
      rw [hind, integral_indicator_one MeasurableSet.of_discrete]
    rw [hsum_int, Finset.sum_range_succ']
    have hzero_le :
        π.real {ω : Fin (m' + 1) → ZMod n | closedFormWriteCell (extendInputs ω) 0 = j} ≤ 1 := by
      calc π.real {ω | closedFormWriteCell (extendInputs ω) 0 = j}
          ≤ π.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    let p : ZMod n → ℝ := fun u ↦ ν.real {u}
    have hp_nonneg : ∀ u : ZMod n, 0 ≤ p u := fun _ ↦ measureReal_nonneg
    have hp_sum : ∑ u : ZMod n, p u = 1 := sum_measureReal_singleton_zmod ν
    have hdiff_nonneg : ∀ δ : ZMod n, 0 ≤ diffPMF p δ := diffPMF_nonneg hp_nonneg
    have hdiff_sum : ∑ δ : ZMod n, diffPMF p δ = 1 := sum_diffPMF_eq_one hp_sum
    have hterm_eq : ∀ s ∈ Finset.range m',
        π.real {ω : Fin (m' + 1) → ZMod n | closedFormWriteCell (extendInputs ω) (s + 1) = j} =
          diffPMF p (((j : ℕ) : ZMod n) - ((s + 2 : ℕ) : ZMod n)) := by
      intro s hs
      have hs' : s < m' := Finset.mem_range.mp hs
      have hset_eq :
          {ω : Fin (m' + 1) → ZMod n | closedFormWriteCell (extendInputs ω) (s + 1) = j} =
            {ω : Fin (m' + 1) → ZMod n |
              ω ⟨s + 1, Nat.succ_lt_succ hs'⟩ - ω ⟨s, Nat.lt_succ_of_lt hs'⟩ =
                ((j : ℕ) : ZMod n) - ((s + 2 : ℕ) : ZMod n)} := by
        ext ω; exact closedFormWriteCell_extendInputs_succ_eq_iff ω hs' j
      have hne : (⟨s, Nat.lt_succ_of_lt hs'⟩ : Fin (m' + 1)) ≠ ⟨s + 1, Nat.succ_lt_succ hs'⟩ := by
        intro h
        have hval : s = s + 1 := congrArg Fin.val h
        omega
      rw [hset_eq]
      exact measureReal_sub_eq_diffPMF ν hne _
    rw [Finset.sum_congr rfl hterm_eq]
    let Q : ℕ := m' / n
    have hn_pos : 0 < n := NeZero.pos n
    have hm'_le : m' ≤ (Q + 1) * n := by
      have hdiv : n * Q + m' % n = m' := Nat.div_add_mod m' n
      have hmod : m' % n < n := Nat.mod_lt m' hn_pos
      have hmul : (Q + 1) * n = n * Q + n := by ring
      omega
    have hpart_le :
        (∑ s ∈ Finset.range m', diffPMF p (((j : ℕ) : ZMod n) - ((s + 2 : ℕ) : ZMod n))) ≤
          ((Q + 1 : ℕ) : ℝ) := by
      calc (∑ s ∈ Finset.range m', diffPMF p (((j : ℕ) : ZMod n) - ((s + 2 : ℕ) : ZMod n)))
          ≤ ∑ s ∈ Finset.range ((Q + 1) * n),
              diffPMF p (((j : ℕ) : ZMod n) - ((s + 2 : ℕ) : ZMod n)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm'_le)
              fun _ _ _ ↦ hdiff_nonneg _
        _ = ((Q + 1 : ℕ) : ℝ) := sum_range_mul_shift_pmf_eq hdiff_sum ((j : ℕ) : ZMod n) (Q + 1)
    have hQ_le : (Q : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      rw [le_div_iff₀ hn_real]
      have hnat : Q * n ≤ m' + 1 := (Nat.div_mul_le_self m' n).trans (Nat.le_succ m')
      exact_mod_cast hnat
    have hQ1 : ((Q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 := by push_cast; rfl
    linarith

private theorem sixteen_le_rpow_two_thirds {q : ℕ} (hq : 64 ≤ q) :
    (16 : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := by
  have h64_pow : (64 : ℝ) ^ (2 / 3 : ℝ) = 16 := by
    have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h64, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hq_real : (64 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [← h64_pow]
  exact Real.rpow_le_rpow (by norm_num) hq_real (by norm_num)

private theorem selfRandRewriteTarget_pos_of_two_le {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) :
    0 < selfRandRewriteTarget n (q : ℝ) := by
  unfold selfRandRewriteTarget
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hrpow_lt : (q : ℝ) ^ (2 / 3 : ℝ) < (q : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq1 (by norm_num : (2 / 3 : ℝ) < 1)
  exact mul_pos hn_pos (sub_pos.mpr hrpow_lt)

private theorem ceil_selfRandRewriteTarget_le_mul (n q : ℕ) :
    ⌈selfRandRewriteTarget n (q : ℝ)⌉₊ ≤ n * q := by
  rw [Nat.ceil_le]
  unfold selfRandRewriteTarget
  have hrpow : (0 : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast
  nlinarith

/-- **Theorem 1 (finite-$q$ explicit high-probability bound on every cell load).**
For any $n = l^k > 0$, any i.i.d. input probability measure $\nu$ on $\mathbb{Z}_{l^k}$, and any
charge capacity $q \ge 64$, after $m = \lceil l^k (q - q^{2/3}) \rceil$ rewrites of the
self-randomized modulation code, every cell $j \in \mathrm{Fin}(l^k)$ has charge level at most
$q - 3$ with probability at least $1 - l^k \exp(-q^{1/3} / (8 l^k))$. -/
theorem theorem_selfRand_highProb_rewrites {l k : ℕ} [NeZero (l ^ k)]
    (ν : Measure (ZMod (l ^ k))) [IsProbabilityMeasure ν]
    {q : ℕ} (hq : 64 ≤ q) :
    1 - selfRandFailureBound (l ^ k) (q : ℝ) ≤
      (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ ↦ ν).real
        {ω | ∀ j : Fin (l ^ k),
          stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω)
            ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ j ≤ q - 3} := by
  let n : ℕ := l ^ k
  let m : ℕ := ⌈selfRandRewriteTarget n (q : ℝ)⌉₊
  let π : Measure (Fin m → ZMod n) := Measure.pi fun _ : Fin m ↦ ν
  let ε : ℝ := (q : ℝ) ^ (2 / 3 : ℝ) / 2
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have htarget_pos : 0 < selfRandRewriteTarget n (q : ℝ) :=
    selfRandRewriteTarget_pos_of_two_le hn_pos (by omega)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr htarget_pos
  have hm_le : m ≤ n * q := ceil_selfRandRewriteTarget_le_mul n q
  have hm_lt : (m : ℝ) < selfRandRewriteTarget n (q : ℝ) + 1 :=
    Nat.ceil_lt_add_one (le_of_lt htarget_pos)
  have h16 : (16 : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := sixteen_le_rpow_two_thirds hq
  have hε_nonneg : 0 ≤ ε := by dsimp [ε]; linarith
  have hexp_bound : ∀ j : Fin n,
      (∫ ω, trajCellLoad m j ω ∂π) + ε ≤ (q : ℝ) - 3 := by
    intro j
    have hint := integral_trajCellLoad_le ν m j
    have hdiv_le : (m : ℝ) / (n : ℝ) ≤ (q : ℝ) - (q : ℝ) ^ (2 / 3 : ℝ) + 1 := by
      have h1 : (m : ℝ) / (n : ℝ) ≤ (selfRandRewriteTarget n (q : ℝ) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt hm_lt) (le_of_lt hn_real)
      have h2 : (selfRandRewriteTarget n (q : ℝ) + 1) / (n : ℝ) =
          (q : ℝ) - (q : ℝ) ^ (2 / 3 : ℝ) + 1 / (n : ℝ) := by
        unfold selfRandRewriteTarget
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_real
        field_simp [hn0]
      have h3 : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_real]
        exact_mod_cast hn_pos
      linarith
    dsimp [ε]
    linarith
  let good : Set (Fin m → ZMod n) :=
    {ω | ∀ j : Fin n,
      stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m j ≤ q - 3}
  let bad : Fin n → Set (Fin m → ZMod n) := fun j ↦
    {ω | ε ≤ trajCellLoad m j ω - ∫ ω', trajCellLoad m j ω' ∂π}
  have hcompl_sub : goodᶜ ⊆ ⋃ j : Fin n, bad j := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good] at hω
    push Not at hω
    rcases hω with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq, bad]
    have hload_gt : ((q - 3 : ℕ) : ℝ) < trajCellLoad m j ω := by
      unfold trajCellLoad
      exact_mod_cast hj
    have hq_sub : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
    have hE := hexp_bound j
    linarith
  have hbad_le : π.real goodᶜ ≤ selfRandFailureBound n (q : ℝ) := by
    calc π.real goodᶜ
        ≤ π.real (⋃ j : Fin n, bad j) := measureReal_mono hcompl_sub
      _ ≤ ∑ j : Fin n, π.real (bad j) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _j : Fin n, Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦
            measureReal_trajCellLoad_sub_integral_ge_le_of_le_mul
              hm_pos hm_le j (fun _ ↦ ν) hε_nonneg
      _ = (n : ℝ) * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (q : ℝ))) := by
          simp
      _ = selfRandFailureBound n (q : ℝ) :=
          union_mcdiarmid_bound_eq_selfRandFailureBound hn_pos hq_pos
  have hcompl_eq : π.real goodᶜ = 1 - π.real good := by
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  change 1 - selfRandFailureBound n (q : ℝ) ≤ π.real good
  linarith

/-- **Theorem 1 (finite-$q$ high-probability capacity guarantee).**
For any $n = l^k > 0$, any i.i.d. input probability measure $\nu$ on $\mathbb{Z}_{l^k}$, and any
charge capacity $q \ge 64$, after $\lceil l^k (q - q^{2/3}) \rceil$ rewrites of the
self-randomized modulation code, the flash memory state remains within $q$-level operational
capacity (`IsWithinCapacity q`) with probability at least $1 - l^k \exp(-q^{1/3} / (8 l^k))$. -/
theorem theorem_selfRand_withinCapacity_highProb {l k : ℕ} [NeZero (l ^ k)]
    (ν : Measure (ZMod (l ^ k))) [IsProbabilityMeasure ν]
    {q : ℕ} (hq : 64 ≤ q) :
    1 - selfRandFailureBound (l ^ k) (q : ℝ) ≤
      (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ ↦ ν).real
        {ω | IsWithinCapacity q
          (stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω)
            ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊)} := by
  refine (theorem_selfRand_highProb_rewrites ν hq).trans (measureReal_mono ?_)
  intro ω hω j
  have hj := hω j
  omega

/-- **Theorem 1 (polynomial $1 - 1/q^d$ high-probability guarantee as $q \to \infty$).**
For any $n = l^k > 0$, any i.i.d. input probability measure $\nu$ on $\mathbb{Z}_{l^k}$, and any
polynomial degree $d \in \mathbb{N}$, for all sufficiently large $q \in \mathbb{N}$ the
self-randomized modulation code performs at least $\lceil l^k (q - q^{2/3}) \rceil$ rewrites
within $q$-level capacity with probability at least $1 - 1 / q^d$. -/
theorem theorem_selfRand_eventually_poly_highProb {l k : ℕ} [NeZero (l ^ k)]
    (ν : Measure (ZMod (l ^ k))) [IsProbabilityMeasure ν] (d : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      1 - 1 / (q : ℝ) ^ d ≤
        (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ ↦ ν).real
          {ω | IsWithinCapacity q
            (stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω)
              ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊)} := by
  have hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ d * selfRandFailureBound (l ^ k) (q : ℝ))
      atTop (nhds 0) :=
    (tendsto_rpow_mul_selfRandFailureBound_atTop_zero (NeZero.pos (l ^ k)) d).comp
      tendsto_natCast_atTop_atTop
  have hev_lt : ∀ᶠ q : ℕ in atTop,
      (q : ℝ) ^ d * selfRandFailureBound (l ^ k) (q : ℝ) < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev_lt, eventually_ge_atTop 64] with q hq_lt hq64
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hfail_le : selfRandFailureBound (l ^ k) (q : ℝ) ≤ 1 / (q : ℝ) ^ d := by
    rw [le_div_iff₀ hqd_pos, mul_comm]
    exact le_of_lt hq_lt
  have hprob := theorem_selfRand_withinCapacity_highProb ν hq64
  linarith

/-- Unconditional termination of `selfRandEncode`: starting from `zeroCellState n`, some cell
reaches charge level `q` in finitely many steps. -/
theorem exists_le_cellMaxCharge_selfRand {n : ℕ} [NeZero n] (q : ℕ) (x : ℕ → ZMod n) :
    ∃ t, q ≤ cellMaxCharge (stateTrajectory selfRandEncode (zeroCellState n) x t) :=
  exists_le_cellMaxCharge_of_step_l1Norm _ fun t ↦ by
    rw [cellL1Norm_stateTrajectory_selfRand, cellL1Norm_stateTrajectory_selfRand]

/-- **Theorem 1 (stopping-time formulation).** Under the hypotheses of Theorem 1 ($q \ge 64$,
arbitrary i.i.d. measure $\nu$ on $\mathbb{Z}_{l^k}$), the stopping time $t_i = \min\{t \mid
d_i(t) \ge q\}$ of the self-randomized modulation code strictly exceeds
$\lceil l^k (q - q^{2/3}) \rceil$ (so at least $\lceil l^k (q - q^{2/3}) \rceil$ operational
rewrites succeed before erasure) with probability at least
$1 - l^k \exp(-q^{1/3} / (8 l^k))$. -/
theorem theorem_selfRand_stoppingTime_gt_highProb {l k : ℕ} [NeZero (l ^ k)]
    (ν : Measure (ZMod (l ^ k))) [IsProbabilityMeasure ν]
    {q : ℕ} (hq : 64 ≤ q) :
    1 - selfRandFailureBound (l ^ k) (q : ℝ) ≤
      (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ ↦ ν).real
        {ω | ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ <
          cellStoppingTime q
            (stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω))
            (exists_le_cellMaxCharge_selfRand q (extendInputs ω))} := by
  refine (theorem_selfRand_withinCapacity_highProb ν hq).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  have hle : cellStoppingTime q
      (stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω))
      (exists_le_cellMaxCharge_selfRand q (extendInputs ω)) ≤
      ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ := Nat.le_of_not_lt hlt
  have hspec := q_le_cellMaxCharge_cellStoppingTime q
    (stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω))
    (exists_le_cellMaxCharge_selfRand q (extendInputs ω))
  have hmono := cellMaxCharge_mono
    (isValidModulationCode_selfRand.monotone_stateTrajectory
      (zeroCellState (l ^ k)) (extendInputs ω) hle)
  have hcap : cellMaxCharge
      (stateTrajectory selfRandEncode (zeroCellState (l ^ k)) (extendInputs ω)
        ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊) ≤ q - 1 := by
    rw [cellMaxCharge_le_iff]
    intro j
    have hj := hω j
    omega
  omega

/-- **Theorem 1 asymptotic optimality for the integer rewrite count
$\lceil l^k(q - q^{2/3})\rceil$.**
For any $l \ge 1$ and $k \in \mathbb{N}$, the ratio of the integer rewrite count
$\lceil l^k (q - q^{2/3}) \rceil$ to the physical upper bound $l^k (q - 1)$ converges to $1$ as
$q \to \infty$. -/
theorem tendsto_selfRand_ceil_rewrite_ratio_atTop_one {l k : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun q : ℕ ↦
        (⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ : ℝ) / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1)))
      atTop (nhds 1) := by
  have hn_pos : 0 < l ^ k := Nat.pow_pos (by omega)
  have hlow : Tendsto (fun q : ℕ ↦
      selfRandRewriteTarget (l ^ k) (q : ℝ) / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1)))
      atTop (nhds 1) :=
    tendsto_selfRand_nat_rewrite_ratio_atTop_one hn_pos
  have hden_atTop : Tendsto (fun q : ℕ ↦ ((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1)) atTop atTop := by
    have hq_sub : Tendsto (fun q : ℕ ↦ (q : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop (Nat.cast_pos.mpr hn_pos) hq_sub
  have hinv : Tendsto (fun q : ℕ ↦ 1 / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1))) atTop (nhds 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp hden_atTop
  have hhigh : Tendsto (fun q : ℕ ↦
      selfRandRewriteTarget (l ^ k) (q : ℝ) / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1)) +
        1 / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1))) atTop (nhds 1) := by
    simpa using hlow.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hden_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1) := by
      have hq1 : (1 : ℝ) < (q : ℝ) := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      exact mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hq1)
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (le_of_lt hden_pos)
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hden_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1) := by
      have hq1 : (1 : ℝ) < (q : ℝ) := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      exact mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hq1)
    have htarget_nonneg : 0 ≤ selfRandRewriteTarget (l ^ k) (q : ℝ) :=
      le_of_lt (selfRandRewriteTarget_pos_of_two_le hn_pos hq)
    have hceil_le : (⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ : ℝ) ≤
        selfRandRewriteTarget (l ^ k) (q : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one htarget_nonneg)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hceil_le (le_of_lt hden_pos)

/-! ### Remarks 2 & 4: Storage Efficiency Limit and Group-Theoretic Cell-Count Analysis -/

/-- The Section V loss factor $\eta(q)$ for `selfRandRewriteTarget n q` converges to $0$ as
$q \to \infty$. -/
theorem tendsto_selfRand_lossFactor_atTop_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (fun q : ℕ ↦ lossFactor n q (selfRandRewriteTarget n (q : ℝ))) atTop (nhds 0) := by
  have h : Tendsto (fun q : ℕ ↦ (1 : ℝ) -
      selfRandRewriteTarget n (q : ℝ) / ((n : ℝ) * ((q : ℝ) - 1))) atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_selfRand_nat_rewrite_ratio_atTop_one hn)
  rw [sub_self] at h; exact h

/-- **Remark 2 storage efficiency convergence to the upper bound $k \log_2 l$.**
When the self-randomized modulation code uses $n = l^k$ cells to store an arbitrary $k$-variable
over $\mathbb{Z}_l$ ($I_0 = k \log_2 l$ bits per rewrite), the storage efficiency achieved by
$n(q - q^{2/3})$ rewrites converges to the theoretical upper bound $k \log_2 l$ of Equation (7)
(`eq:storage_efficiency_bound`) as $q \to \infty$. -/
theorem tendsto_selfRand_storageEfficiency_atTop {l k : ℕ} (hl : 0 < l) :
    Tendsto (fun q : ℕ ↦ storageEfficiency (l ^ k) q (selfRandRewriteTarget (l ^ k) (q : ℝ))
      ((k : ℝ) * Real.logb 2 (l : ℝ))) atTop (nhds ((k : ℝ) * Real.logb 2 (l : ℝ))) := by
  have hn : 0 < l ^ k := Nat.pow_pos hl
  simp_rw [storageEfficiency_eq_one_sub_lossFactor_mul]
  have h1 : Tendsto (fun q : ℕ ↦ (1 : ℝ) -
      lossFactor (l ^ k) q (selfRandRewriteTarget (l ^ k) (q : ℝ))) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_selfRand_lossFactor_atTop_zero hn)
  rw [sub_zero] at h1
  have hmul := h1.mul_const ((k : ℝ) * Real.logb 2 (l : ℝ))
  rw [one_mul] at hmul; exact hmul

/-- **Remark 4 (pigeonhole impossibility on $n = l^k - 1$ cells without a no-op).**
For any alphabet size $M = l^k \ge 1$, no cell-selection map $\phi : \mathrm{ZMod}\,M \to
\mathrm{Fin}\,(M - 1)$ can be injective; hence an always-incrementing single-cell encoder on
$M - 1 = l^k - 1$ cells cannot assign distinct cell increments to all $l^k$ input differences. -/
theorem not_injective_zmod_to_fin_pred {M : ℕ} [NeZero M]
    (ϕ : ZMod M → Fin (M - 1)) : ¬Function.Injective ϕ := by
  intro hinj
  have hcard := Fintype.card_le_of_injective ϕ hinj
  rw [ZMod.card M, Fintype.card_fin] at hcard
  have hpos : 0 < M := NeZero.pos M
  omega

/-- On $n = M = l^k$ cells, for every message difference $\Delta x \in \mathbb{Z}_M$ and every
target cell $j \in \mathbb{Z}_M$, as the shift $a$ ranges over $\mathbb{Z}_M$ there is a unique
shift $a$ in the period of length $M$ such that $\Delta x + a = j$. -/
theorem card_shifts_hitting_cell_eq_one {M : ℕ} [NeZero M] (Δx j : ZMod M) :
    (Finset.univ.filter (fun a : ZMod M ↦ Δx + a = j)).card = 1 := by
  rw [Finset.card_eq_one]; refine ⟨j - Δx, ?_⟩; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩

/-- **Remark 4 (impossibility of uniform period-$l^k$ cell visitation on $n = l^k - 1$ cells).**
For $M = l^k > 2$, no period-$M$ cell-index schedule $w : \mathrm{ZMod}\,M \to \mathrm{Fin}\,(M-1)$
can visit every cell $j \in \mathrm{Fin}\,(M - 1)$ an equal integer number of times $c$ over a
cycle of $M$ steps (since $(M - 1) \cdot c = M$ has no solution in $\mathbb{N}$ for $M > 2$). -/
theorem not_uniform_fibers_zmod_to_fin_pred {M : ℕ} [NeZero M] (hM : 2 < M)
    (w : ZMod M → Fin (M - 1)) (c : ℕ) :
    ¬(∀ j : Fin (M - 1), (Finset.univ.filter (fun a : ZMod M ↦ w a = j)).card = c) := by
  intro hunif
  have hsum : (∑ j : Fin (M - 1), (Finset.univ.filter (fun a : ZMod M ↦ w a = j)).card) =
      (M - 1) * c := by
    rw [Finset.sum_congr rfl fun j _ ↦ hunif j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have htotal : (∑ j : Fin (M - 1), (Finset.univ.filter (fun a : ZMod M ↦ w a = j)).card) =
      (Finset.univ : Finset (ZMod M)).card :=
    ((Finset.card_eq_sum_card_image w (Finset.univ : Finset (ZMod M))).trans
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ hwa; exact hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hwa⟩))).symm
  rw [htotal, Finset.card_univ, ZMod.card M] at hsum
  rcases eq_or_ne c 0 with rfl | hc0
  · omega
  · rcases eq_or_ne c 1 with rfl | hc1
    · omega
    · have hge : 2 * (M - 1) ≤ (M - 1) * c := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (M - 1) (by omega)
      omega

end Papers.arxiv_0910_2005
