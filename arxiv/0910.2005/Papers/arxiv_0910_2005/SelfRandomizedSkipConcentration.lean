module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0910_2005.SelfRandomizedConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.SubGaussian

/-!
# Section III: Theorem 1 Direct Concentration for the Skip-on-Repeat Encoder

Proves Theorem 1 (`flashcodes.tex:393-397`) directly for the literal Step-1 skip-on-repeat
encoder `selfRandEncodeSkip` across all `l, k : ℕ` with `[NeZero (l ^ k)]` and every i.i.d.
probability measure `ν` on `ZMod (l ^ k)`:
* Case 1 (`|supp ν| ≤ 1`): stutter compression freezes after at most 1 write.
* Case 2 (`|supp ν| = 2`): alternating input parity modulo `n` bounds cell loads by `m / n + 3`.
* Case 3 (`3 ≤ |supp ν|`): Doeblin minorization on `(x_t, r_t mod n)`, truncated Poisson
  equation, and Hoeffding–Azuma martingale exponential bounds.
-/

public section

namespace Papers.arxiv_0910_2005

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Local Definitional Bridges for Imported Helpers -/

private theorem selfRandRewriteTarget_eq (n : ℕ) (q : ℝ) :
    selfRandRewriteTarget n q = (n : ℝ) * (q - q ^ (2 / 3 : ℝ)) := rfl

private theorem selfRandEncodeSkip_eq {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    selfRandEncodeSkip s x = if selfRandDecode s = x then s else selfRandEncode s x := rfl

private theorem selfRandEncode_eq {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    selfRandEncode s x = incrCell s (selfRandWriteCell s x) := rfl

private theorem selfRandDelta_eq {n : ℕ} (s : CellState n) (x : ZMod n) :
    selfRandDelta s x = x - selfRandDecode s := rfl

private theorem selfRandShift_eq (n r : ℕ) :
    selfRandShift n r = ((r + 1 : ℕ) : ZMod n) := rfl

private theorem skipTransitionKernel_eq {n : ℕ} (p : ZMod n → ℝ) (x₀ r₀ x₁ r₁ : ZMod n) :
    skipTransitionKernel p x₀ r₀ x₁ r₁ =
      if x₁ = x₀ then if r₁ = r₀ then p x₀ else 0 else if r₁ = r₀ + 1 then p x₁ else 0 := rfl

private theorem skipStationaryWeight_eq {n : ℕ} (p : ZMod n → ℝ) (xr : ZMod n × ZMod n) :
    skipStationaryWeight p xr = p xr.1 / (n : ℝ) := rfl

/-! ### Common Support, Product-Measure, and Rewrite-Target Helpers -/

private theorem sum_measureReal_singleton_zmod {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] :
    ∑ u : ZMod n, ν.real {u} = 1 := by
  have huniv : (Set.univ : Set (ZMod n)) =
      ⋃ u ∈ (Finset.univ : Finset (ZMod n)), ({u} : Set (ZMod n)) := by ext x; simp
  have hdisj : ((Finset.univ : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint
      (fun u : ZMod n ↦ ({u} : Set (ZMod n))) :=
    fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv
  have hsum : ν Set.univ = ∑ u : ZMod n, ν {u} := by
    rw [huniv, measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete]
  have hreal := congrArg ENNReal.toReal hsum
  rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_sum fun u _ ↦ measure_ne_top ν _] at hreal
  simpa [measureReal_def] using hreal.symm

private noncomputable def supportZMod {n : ℕ} [NeZero n] (ν : Measure (ZMod n)) :
    Finset (ZMod n) :=
  Finset.univ.filter fun u ↦ 0 < ν.real {u}

private theorem supportZMod_nonempty {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] : (supportZMod ν).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ u : ZMod n, ν.real {u} = 0 := fun u ↦ by
    have hu : u ∉ supportZMod ν := by rw [h]; exact Finset.notMem_empty u
    rw [supportZMod, Finset.mem_filter] at hu
    exact le_antisymm (not_lt.mp fun hlt ↦ hu ⟨Finset.mem_univ u, hlt⟩) measureReal_nonneg
  have hsum := sum_measureReal_singleton_zmod ν; simp [h0] at hsum

private theorem measureReal_pi_mem_support {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ ν).real {ω | ∀ i : Fin m, ω i ∈ supportZMod ν} = 1 := by
  have hcompl0 : ν ((supportZMod ν : Set (ZMod n))ᶜ) = 0 := by
    have hset : (supportZMod ν : Set (ZMod n))ᶜ =
        ⋃ u ∈ (Finset.univ \ supportZMod ν), ({u} : Set (ZMod n)) := by
      ext u; simp [Finset.mem_sdiff]
    have hdisj : ((Finset.univ \ supportZMod ν : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint
        (fun u : ZMod n ↦ ({u} : Set (ZMod n))) :=
      fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv
    rw [hset, measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu' := (Finset.mem_sdiff.mp hu).2
    rw [supportZMod, Finset.mem_filter] at hu'
    have hreal : ν.real {u} = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hu' ⟨Finset.mem_univ u, hlt⟩) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top ν {u})
  have hS1 : ν (supportZMod ν : Set (ZMod n)) = 1 := by
    have h := measure_add_measure_compl (μ := ν) (s := (supportZMod ν : Set (ZMod n)))
      MeasurableSet.of_discrete
    rw [hcompl0, add_zero, measure_univ] at h; exact h
  have hpi : {ω : Fin m → ZMod n | ∀ i : Fin m, ω i ∈ supportZMod ν} =
      Set.pi Set.univ fun _ : Fin m ↦ (supportZMod ν : Set (ZMod n)) := by ext ω; simp [Set.mem_pi]
  rw [measureReal_def, hpi, Measure.pi_pi, hS1]; simp

private theorem sixteen_le_rpow_two_thirds {q : ℕ} (hq : 64 ≤ q) :
    (16 : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := by
  have h64 : (64 : ℝ) ^ (2 / 3 : ℝ) = 16 := by
    rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  exact h64 ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq) (by norm_num)

private theorem selfRandRewriteTarget_pos_of_two_le {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) :
    0 < selfRandRewriteTarget n (q : ℝ) := by
  rw [selfRandRewriteTarget_eq]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hrpow : (q : ℝ) ^ (2 / 3 : ℝ) < (q : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq1 (by norm_num : (2 / 3 : ℝ) < 1)
  exact mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hrpow)

private theorem ceil_selfRandRewriteTarget_le_mul (n q : ℕ) :
    ⌈selfRandRewriteTarget n (q : ℝ)⌉₊ ≤ n * q := by
  rw [Nat.ceil_le, selfRandRewriteTarget_eq]
  have := Real.rpow_nonneg (Nat.cast_nonneg q) (2 / 3 : ℝ)
  have := Nat.cast_nonneg (α := ℝ) n; push_cast; nlinarith

private theorem div_ceil_selfRandRewriteTarget_le {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) :
    (⌈selfRandRewriteTarget n (q : ℝ)⌉₊ : ℝ) / (n : ℝ) ≤
      (q : ℝ) - (q : ℝ) ^ (2 / 3 : ℝ) + 1 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := div_le_div_of_nonneg_right
    (le_of_lt (Nat.ceil_lt_add_one (le_of_lt (selfRandRewriteTarget_pos_of_two_le hn hq))))
    (le_of_lt hn_real)
  have h2 : (selfRandRewriteTarget n (q : ℝ) + 1) / (n : ℝ) =
      (q : ℝ) - (q : ℝ) ^ (2 / 3 : ℝ) + 1 / (n : ℝ) := by
    rw [selfRandRewriteTarget_eq]; have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_real; field_simp [hn0]
  have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_real]; exact_mod_cast hn
  linarith

/-! ### Case 1: Degenerate Support (`|supp ν| ≤ 1`) -/

private theorem stutterCount_const_le_one {n m : ℕ} (a : ZMod n) (ω : Fin m → ZMod n)
    (hω : ∀ i : Fin m, ω i = a) : stutterCount (extendInputs ω) m ≤ 1 := by
  have haux : ∀ t ≤ m, stutterCount (extendInputs ω) t ≤ 1 := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rcases t with _ | s
      · rw [stutterCount_succ]; simp only [stutterCount_zero]; split_ifs <;> omega
      · have hs1 : s + 1 < m := ht
        have hs0 : s < m := Nat.lt_of_succ_lt hs1
        have hprev : prevInput (extendInputs ω) (s + 1) = extendInputs ω (s + 1) := by
          rw [prevInput_succ, extendInputs_of_lt ω hs0, extendInputs_of_lt ω hs1,
            hω ⟨s, hs0⟩, hω ⟨s + 1, hs1⟩]
        rw [stutterCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd hprev h]
        exact ih (Nat.le_of_succ_le ht)
  exact haux m le_rfl

private theorem selfRandSkip_withinCapacity_of_card_le_one {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] (hcard : (supportZMod ν).card ≤ 1)
    {q : ℕ} (hq : 2 ≤ q) :
    (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget n (q : ℝ)⌉₊ ↦ ν).real
        {ω | IsWithinCapacity q (stateTrajectory selfRandEncodeSkip (zeroCellState n)
          (extendInputs ω) ⌈selfRandRewriteTarget n (q : ℝ)⌉₊)} = 1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (le_antisymm hcard (Finset.one_le_card.mpr (supportZMod_nonempty ν)))
  let m := ⌈selfRandRewriteTarget n (q : ℝ)⌉₊
  have hsub : {ω : Fin m → ZMod n | ∀ i : Fin m, ω i ∈ supportZMod ν} ⊆
      {ω : Fin m → ZMod n | IsWithinCapacity q
        (stateTrajectory selfRandEncodeSkip (zeroCellState n) (extendInputs ω) m)} := by
    intro ω hω j
    have hωa : ∀ i : Fin m, ω i = a := fun i ↦ by
      have hi := hω i; rw [ha, Finset.mem_singleton] at hi; exact hi
    have hst := stutterCount_const_le_one a ω hωa
    have hle_norm :
        stateTrajectory selfRandEncode (zeroCellState n) (stutterCompress (extendInputs ω))
            (stutterCount (extendInputs ω) m) j ≤
          cellL1Norm (stateTrajectory selfRandEncode (zeroCellState n)
            (stutterCompress (extendInputs ω)) (stutterCount (extendInputs ω) m)) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [cellL1Norm_stateTrajectory_selfRand] at hle_norm
    rw [stateTrajectory_selfRandEncodeSkip_eq_compress]; omega
  refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
  calc (1 : ℝ) = (Measure.pi fun _ : Fin m ↦ ν).real
        {ω | ∀ i : Fin m, ω i ∈ supportZMod ν} := (measureReal_pi_mem_support ν m).symm
    _ ≤ _ := measureReal_mono hsub

/-! ### Case 2: Two-Point Support (`|supp ν| = 2`) -/

private def altSeq {n : ℕ} (u₁ u₀ : ZMod n) (s : ℕ) : ZMod n := if Even s then u₁ else u₀

private theorem stateTrajectory_selfRandEncodeSkip_eq_alt {n : ℕ} [NeZero n]
    {a b : ZMod n} (hab : a ≠ b) (x : ℕ → ZMod n) (m : ℕ)
    (hx : ∀ t < m, x t ∈ ({a, b} : Finset (ZMod n))) :
    ∀ t ≤ m,
      stateTrajectory selfRandEncodeSkip (zeroCellState n) x t = zeroCellState n ∨
        ∃ u₁ u₀ : ZMod n, ∃ r : ℕ, u₁ ≠ u₀ ∧ ({u₁, u₀} : Finset (ZMod n)) = {a, b} ∧
          1 ≤ r ∧ r ≤ t ∧ stateTrajectory selfRandEncodeSkip (zeroCellState n) x t =
            stateTrajectory selfRandEncode (zeroCellState n) (altSeq u₁ u₀) r := by
  intro t ht
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    have hxt : x t ∈ ({a, b} : Finset (ZMod n)) := hx t ht
    rcases ih (Nat.le_of_succ_le ht) with h0 | ⟨u₁, u₀, r, hu, hset, hr1, hrt, heq⟩
    · rw [stateTrajectory_succ, h0, selfRandEncodeSkip_eq, selfRandDecode_zero]
      split_ifs
      · exact Or.inl rfl
      · let other : ZMod n := if x t = a then b else a
        have hne : x t ≠ other := by
          dsimp [other]; split_ifs with hxa <;> [exact hxa ▸ hab; exact hxa]
        have hpair : ({x t, other} : Finset (ZMod n)) = {a, b} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
          ext z; dsimp [other]; rcases hxt with rfl | rfl <;> simp [hab.symm, or_comm]
        refine Or.inr ⟨x t, other, 1, hne, hpair, le_rfl, by omega, ?_⟩
        simp [stateTrajectory_succ, altSeq]
    · rw [stateTrajectory_succ, heq, selfRandEncodeSkip_eq]
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hdec : selfRandDecode (stateTrajectory selfRandEncode (zeroCellState n)
          (altSeq u₁ u₀) r) = if Even r' then u₁ else u₀ := by
        rw [selfRandDecode_stateTrajectory_selfRand, hr', Nat.succ_eq_add_one, prevInput_succ,
          altSeq]
      split_ifs with hrep
      · exact Or.inr ⟨u₁, u₀, r, hu, hset, hr1, by omega, rfl⟩
      · have hxpair : x t = u₁ ∨ x t = u₀ := by
          have : x t ∈ ({u₁, u₀} : Finset (ZMod n)) := hset ▸ hxt
          simpa [Finset.mem_insert, Finset.mem_singleton] using this
        have hnext : x t = altSeq u₁ u₀ r := by
          simp only [hr', Nat.succ_eq_add_one, altSeq, Nat.even_add_one]
          by_cases hev : Even r'
          · simp only [hev, ↓reduceIte, not_true_eq_false] at hdec ⊢
            rcases hxpair with rfl | rfl <;> [exact absurd hdec hrep; rfl]
          · simp only [hev, ↓reduceIte, not_false_eq_true] at hdec ⊢
            rcases hxpair with rfl | rfl <;> [rfl; exact absurd hdec hrep]
        refine Or.inr ⟨u₁, u₀, r + 1, hu, hset, by omega, by omega, ?_⟩
        rw [hnext, stateTrajectory_succ]

private theorem sum_range_mul_block_le {period : ℕ} (hper : 0 < period) (f : ℕ → ℕ)
    (hblock : ∀ b : ℕ, (∑ k ∈ Finset.range period, f (b * period + k)) ≤ 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, f i) ≤ N / period + 1 := by
  have hlt : N ≤ (N / period + 1) * period := by
    have := Nat.div_add_mod N period; have := Nat.mod_lt N hper; nlinarith
  have h2 : ∀ Q : ℕ, (∑ i ∈ Finset.range (Q * period), f i) ≤ Q := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih => rw [Nat.succ_mul, Finset.sum_range_add]; exact add_le_add ih (hblock Q)
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono hlt)).trans (h2 (N / period + 1))

private theorem sum_range_split_even_odd_le (r' : ℕ) (f : ℕ → ℕ) :
    (∑ s ∈ Finset.range r', f s) ≤
      (∑ u ∈ Finset.range ((r' + 1) / 2), f (2 * u)) +
        (∑ v ∈ Finset.range (r' / 2), f (2 * v + 1)) := by
  induction r' with
  | zero => simp
  | succ r' ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.even_or_odd' r' with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega] at ih
      rw [Finset.sum_range_succ (fun u ↦ f (2 * u)) k]; omega
    · rw [show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega] at ih
      rw [Finset.sum_range_succ (fun v ↦ f (2 * v + 1)) k]; omega

private theorem block_sum_ite_two_mul_odd_le {n : ℕ} (hn_odd : ¬ 2 ∣ n)
    (c : ZMod n) (b : ℕ) :
    (∑ k ∈ Finset.range n, if ((2 * (b * n + k) : ℕ) : ZMod n) = c then 1 else 0) ≤ 1 := by
  have hunit : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn_odd)
  rw [← Finset.card_filter]; refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
  have heq : (2 : ZMod n) * ((b * n : ℕ) : ZMod n) + (2 : ZMod n) * (k₁ : ZMod n) =
      (2 : ZMod n) * ((b * n : ℕ) : ZMod n) + (2 : ZMod n) * (k₂ : ZMod n) := by
    simpa [Nat.cast_mul, Nat.cast_add, mul_add] using hk₁.2.trans hk₂.2.symm
  have hval := congrArg ZMod.val (hunit.mul_left_cancel (add_left_cancel heq))
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk₁.1, ZMod.val_natCast, Nat.mod_eq_of_lt hk₂.1] at hval

private theorem block_sum_ite_two_mul_even_le {h : ℕ} (c : ZMod (2 * h)) (b : ℕ) :
    (∑ k ∈ Finset.range h, if ((2 * (b * h + k) : ℕ) : ZMod (2 * h)) = c then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]; refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
  have hmod : 2 * (b * h + k₁) ≡ 2 * (b * h + k₂) [MOD 2 * h] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (hk₁.2.trans hk₂.2.symm)
  exact (Nat.ModEq.add_left_cancel' (b * h)
    (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hmod)).eq_of_lt_of_lt hk₁.1 hk₂.1

private theorem nat_div_cast_le_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact_mod_cast Nat.div_mul_le_self a b

private theorem stateTrajectory_altSeq_le {n : ℕ} [NeZero n] (u₁ u₀ : ZMod n) (r : ℕ) (j : Fin n) :
    (stateTrajectory selfRandEncode (zeroCellState n) (altSeq u₁ u₀) r j : ℝ) ≤
      (r : ℝ) / (n : ℝ) + 3 := by
  rw [stateTrajectory_selfRand_apply]
  rcases r with _ | r'
  · simp
  rw [Finset.sum_range_succ']
  have h0_le : (if closedFormWriteCell (altSeq u₁ u₀) 0 = j then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  let jZ : ZMod n := ((j : ℕ) : ZMod n)
  let cOdd : ZMod n := jZ - (u₀ - u₁) - 2
  let cEven : ZMod n := jZ - (u₁ - u₀) - 3
  have hz_eq (x : ZMod n) : x.val = (j : ℕ) ↔ x = jZ :=
    ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val x, h],
      fun h ↦ by rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]⟩
  have hodd_iff (u : ℕ) :
      closedFormWriteCell (altSeq u₁ u₀) (2 * u + 1) = j ↔ ((2 * u : ℕ) : ZMod n) = cOdd := by
    rw [Fin.ext_iff, val_closedFormWriteCell, prevInput_succ]
    simp only [altSeq, Nat.even_add_one, show Even (2 * u) from even_two_mul u,
      not_true_eq_false, ↓reduceIte, hz_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp [cOdd]; rw [← h]; push_cast; ring
    · rw [show u₀ - u₁ + ((2 * u + 1 + 1 : ℕ) : ZMod n) =
        u₀ - u₁ + ((2 * u : ℕ) : ZMod n) + 2 by push_cast; ring, h]; dsimp [cOdd]; ring
  have heven_iff (v : ℕ) :
      closedFormWriteCell (altSeq u₁ u₀) (2 * v + 1 + 1) = j ↔
        ((2 * v : ℕ) : ZMod n) = cEven := by
    rw [Fin.ext_iff, val_closedFormWriteCell, prevInput_succ]
    have h2v2 : Even (2 * v + 1 + 1) := by
      rw [show 2 * v + 1 + 1 = 2 * (v + 1) by ring]; exact even_two_mul (v + 1)
    have h2v1 : ¬ Even (2 * v + 1) := by rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul v)
    simp only [altSeq, h2v2, ↓reduceIte, h2v1, hz_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp [cEven]; rw [← h]; push_cast; ring
    · rw [show u₁ - u₀ + ((2 * v + 1 + 1 + 1 : ℕ) : ZMod n) =
        u₁ - u₀ + ((2 * v : ℕ) : ZMod n) + 3 by push_cast; ring, h]; dsimp [cEven]; ring
  have hsplit := sum_range_split_even_odd_le r'
    (fun s ↦ if closedFormWriteCell (altSeq u₁ u₀) (s + 1) = j then 1 else 0)
  simp_rw [hodd_iff, heven_iff] at hsplit
  have hn_pos : 0 < n := NeZero.pos n
  by_cases hdvd : 2 ∣ n
  · obtain ⟨h, rfl⟩ := hdvd
    have hh_pos : 0 < h := by omega
    have : NeZero h := ⟨Nat.ne_of_gt hh_pos⟩
    let φ : ZMod (2 * h) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 h) (ZMod 2)
    have hphi_two : ∀ k : ℕ, φ ((2 * k : ℕ) : ZMod (2 * h)) = 0 := fun k ↦ by
      rw [map_natCast, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    have hphi_ne : φ cOdd ≠ φ cEven := by
      dsimp [cOdd, cEven]; simp only [map_sub, map_ofNat]
      generalize φ jZ = a; generalize φ u₀ = b; generalize φ u₁ = c; revert a b c; decide
    have hbound : (∑ s ∈ Finset.range r',
        if closedFormWriteCell (altSeq u₁ u₀) (s + 1) = j then 1 else 0) ≤
        (r' + 1) / (2 * h) + 1 := by
      by_cases h0c : φ cOdd = 0
      · have h0e : φ cEven ≠ 0 := by rw [← h0c]; exact Ne.symm hphi_ne
        have heven0 : (∑ v ∈ Finset.range (r' / 2),
            if ((2 * v : ℕ) : ZMod (2 * h)) = cEven then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (hv ▸ hphi_two v) h0e
        have hodd_le := sum_range_mul_block_le hh_pos
          (fun u ↦ if ((2 * u : ℕ) : ZMod (2 * h)) = cOdd then 1 else 0)
          (block_sum_ite_two_mul_even_le cOdd) ((r' + 1) / 2)
        rw [Nat.div_div_eq_div_mul] at hodd_le
        rw [heven0, add_zero] at hsplit; exact hsplit.trans hodd_le
      · have hodd0 : (∑ u ∈ Finset.range ((r' + 1) / 2),
            if ((2 * u : ℕ) : ZMod (2 * h)) = cOdd then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun hu ↦ absurd (hu ▸ hphi_two u) h0c
        have heven_le := sum_range_mul_block_le hh_pos
          (fun v ↦ if ((2 * v : ℕ) : ZMod (2 * h)) = cEven then 1 else 0)
          (block_sum_ite_two_mul_even_le cEven) (r' / 2)
        rw [hodd0, zero_add] at hsplit
        have hdiv_le : (r' / 2) / h ≤ (r' + 1) / (2 * h) := by
          rw [Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (Nat.le_succ r')
        exact hsplit.trans (heven_le.trans (Nat.add_le_add_right hdiv_le 1))
    have hnat : (∑ s ∈ Finset.range r',
        if closedFormWriteCell (altSeq u₁ u₀) (s + 1) = j then 1 else 0) +
        (if closedFormWriteCell (altSeq u₁ u₀) 0 = j then 1 else 0) ≤
        (r' + 1) / (2 * h) + 2 := by omega
    have hreal : (((∑ s ∈ Finset.range r',
        if closedFormWriteCell (altSeq u₁ u₀) (s + 1) = j then 1 else 0) +
        (if closedFormWriteCell (altSeq u₁ u₀) 0 = j then 1 else 0) : ℕ) : ℝ) ≤
        (((r' + 1) / (2 * h) : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith [nat_div_cast_le_div (r' + 1) (2 * h)]
  · have hodd_le := sum_range_mul_block_le hn_pos
      (fun u ↦ if ((2 * u : ℕ) : ZMod n) = cOdd then 1 else 0)
      (block_sum_ite_two_mul_odd_le hdvd cOdd) ((r' + 1) / 2)
    have heven_le := sum_range_mul_block_le hn_pos
      (fun v ↦ if ((2 * v : ℕ) : ZMod n) = cEven then 1 else 0)
      (block_sum_ite_two_mul_odd_le hdvd cEven) (r' / 2)
    have hnat : (∑ s ∈ Finset.range r',
        if closedFormWriteCell (altSeq u₁ u₀) (s + 1) = j then 1 else 0) +
        (if closedFormWriteCell (altSeq u₁ u₀) 0 = j then 1 else 0) ≤
        2 * ((r' + 1) / (2 * n)) + 3 := by
      have hd1 : ((r' + 1) / 2) / n = (r' + 1) / (2 * n) := Nat.div_div_eq_div_mul ..
      have hd2 : (r' / 2) / n ≤ (r' + 1) / (2 * n) := by
        rw [Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (Nat.le_succ r')
      omega
    have hreal : (((∑ s ∈ Finset.range r',
        if closedFormWriteCell (altSeq u₁ u₀) (s + 1) = j then 1 else 0) +
        (if closedFormWriteCell (altSeq u₁ u₀) 0 = j then 1 else 0) : ℕ) : ℝ) ≤
        2 * (((r' + 1) / (2 * n) : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
    have hdiv := mul_le_mul_of_nonneg_left (nat_div_cast_le_div (r' + 1) (2 * n))
      (by norm_num : (0 : ℝ) ≤ 2)
    have h2n : (2 : ℝ) * (((r' + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) =
        ((r' + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
    linarith

private theorem selfRandSkip_withinCapacity_of_card_eq_two {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] (hcard : (supportZMod ν).card = 2)
    {q : ℕ} (hq : 64 ≤ q) :
    (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget n (q : ℝ)⌉₊ ↦ ν).real
        {ω | IsWithinCapacity q (stateTrajectory selfRandEncodeSkip (zeroCellState n)
          (extendInputs ω) ⌈selfRandRewriteTarget n (q : ℝ)⌉₊)} = 1 := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcard
  let m := ⌈selfRandRewriteTarget n (q : ℝ)⌉₊
  have h16 := sixteen_le_rpow_two_thirds hq
  have hdiv := div_ceil_selfRandRewriteTarget_le (NeZero.pos n) (by omega : 2 ≤ q)
  have hsub : {ω : Fin m → ZMod n | ∀ i : Fin m, ω i ∈ supportZMod ν} ⊆
      {ω : Fin m → ZMod n | IsWithinCapacity q
        (stateTrajectory selfRandEncodeSkip (zeroCellState n) (extendInputs ω) m)} := by
    intro ω hω j
    have hx : ∀ t < m, extendInputs ω t ∈ ({a, b} : Finset (ZMod n)) := fun t ht ↦ by
      rw [extendInputs_of_lt ω ht, ← hS]; exact hω ⟨t, ht⟩
    have hload_real :
        (stateTrajectory selfRandEncodeSkip (zeroCellState n) (extendInputs ω) m j : ℝ) ≤
          (m : ℝ) / (n : ℝ) + 3 := by
      rcases stateTrajectory_selfRandEncodeSkip_eq_alt hab (extendInputs ω) m hx m le_rfl with
        h0 | ⟨u₁, u₀, r, _, _, _, hrm, heq⟩
      · rw [h0, zeroCellState_apply, Nat.cast_zero]
        have : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by positivity
        linarith
      · rw [heq]
        refine (stateTrajectory_altSeq_le u₁ u₀ r j).trans ?_
        linarith [div_le_div_of_nonneg_right (by exact_mod_cast hrm : (r : ℝ) ≤ (m : ℝ))
          (Nat.cast_nonneg n)]
    exact_mod_cast (show (stateTrajectory selfRandEncodeSkip (zeroCellState n)
      (extendInputs ω) m j : ℝ) < (q : ℝ) by linarith)
  refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
  calc (1 : ℝ) = (Measure.pi fun _ : Fin m ↦ ν).real
        {ω | ∀ i : Fin m, ω i ∈ supportZMod ν} := (measureReal_pi_mem_support ν m).symm
    _ ≤ _ := measureReal_mono hsub

/-! ### Case 3: General Support (`3 ≤ |supp ν|`) — Markov Operator, Doeblin Mixing, & Martingale -/

private def skipStateStep {n : ℕ} (z : ZMod n × ZMod n) (x : ZMod n) : ZMod n × ZMod n :=
  if x = z.1 then z else (x, z.2 + 1)

private def skipSeqState {n : ℕ} (x : ℕ → ZMod n) : ℕ → ZMod n × ZMod n
  | 0 => (0, 0)
  | t + 1 => skipStateStep (skipSeqState x t) (x t)

private def skipChain {n : ℕ} : (t : ℕ) → (Fin t → ZMod n) → ZMod n × ZMod n
  | 0, _ => (0, 0)
  | t + 1, η => skipStateStep (skipChain t (Fin.init η)) (η (Fin.last t))

private def skipWriteInc {n : ℕ} (j : Fin n) (z : ZMod n × ZMod n) (x : ZMod n) : ℝ :=
  if x ≠ z.1 ∧ x - z.1 + z.2 + 1 = ((j : ℕ) : ZMod n) then 1 else 0

private def skipLoad {n : ℕ} (j : Fin n) : (t : ℕ) → (Fin t → ZMod n) → ℝ
  | 0, _ => 0
  | t + 1, η =>
    skipLoad j t (Fin.init η) + skipWriteInc j (skipChain t (Fin.init η)) (η (Fin.last t))

private theorem skipSeqState_spec {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) :
    selfRandDecode (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) =
        (skipSeqState x t).1 ∧
      ((cellL1Norm (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) : ℕ) : ZMod n) =
        (skipSeqState x t).2 := by
  induction t with
  | zero => simp [skipSeqState]
  | succ t ih =>
    rw [stateTrajectory_succ, skipSeqState, skipStateStep]
    by_cases hx : x t = (skipSeqState x t).1
    · have hrep : selfRandDecode (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) =
          x t := ih.1.trans hx.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        selfRandEncodeSkip_eq, ite_eq_left_iff.mpr fun h ↦ absurd hrep h]
      exact ih
    · have hrep : selfRandDecode (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) ≠
          x t := fun h ↦ hx (ih.1.symm.trans h).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        selfRandEncodeSkip_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hrep,
        selfRandDecode_selfRandEncode, selfRandEncode_eq, cellL1Norm_incrCell, Nat.cast_add,
        Nat.cast_one, ih.2]
      exact ⟨rfl, rfl⟩

private theorem stateTrajectory_selfRandEncodeSkip_succ_apply {n : ℕ} [NeZero n]
    (x : ℕ → ZMod n) (t : ℕ) (j : Fin n) :
    (stateTrajectory selfRandEncodeSkip (zeroCellState n) x (t + 1) j : ℝ) =
      (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t j : ℝ) +
        skipWriteInc j (skipSeqState x t) (x t) := by
  obtain ⟨hdec, hnorm⟩ := skipSeqState_spec x t
  rw [stateTrajectory_succ, selfRandEncodeSkip_eq, skipWriteInc]
  by_cases hrep : selfRandDecode (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) = x t
  · have hx : x t = (skipSeqState x t).1 := hrep.symm.trans hdec
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hrep h,
      ite_eq_right_iff.mpr fun h ↦ absurd hx h.1, add_zero]
  · have hne : x t ≠ (skipSeqState x t).1 := fun h ↦ hrep (hdec.trans h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrep, selfRandEncode_eq]
    set w := selfRandWriteCell (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) (x t)
    have hw_cast : ((w : ℕ) : ZMod n) = x t - (skipSeqState x t).1 + (skipSeqState x t).2 + 1 := by
      dsimp [w]; rw [coe_selfRandWriteCell, selfRandDelta_eq, selfRandShift_eq, hdec, Nat.cast_add,
        Nat.cast_one, hnorm]; ring
    by_cases hwj : w = j
    · have hcond : x t ≠ (skipSeqState x t).1 ∧
          x t - (skipSeqState x t).1 + (skipSeqState x t).2 + 1 = ((j : ℕ) : ZMod n) :=
        ⟨hne, hw_cast.symm.trans (by rw [hwj])⟩
      rw [hwj, incrCell_self, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Nat.cast_add,
        Nat.cast_one]
    · have hcond : ¬(x t ≠ (skipSeqState x t).1 ∧
          x t - (skipSeqState x t).1 + (skipSeqState x t).2 + 1 = ((j : ℕ) : ZMod n)) := by
        rintro ⟨_, heq⟩; apply hwj; apply Fin.ext
        have hval := congrArg ZMod.val (hw_cast.trans heq)
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt w.isLt, ZMod.val_natCast,
          Nat.mod_eq_of_lt j.isLt] at hval
      rw [incrCell_ne _ (Ne.symm hwj), ite_eq_right_iff.mpr fun h ↦ absurd h hcond, add_zero]

private theorem stateTrajectory_selfRandEncodeSkip_eq_skipLoad {n m : ℕ} [NeZero n]
    (ω : Fin m → ZMod n) (j : Fin n) :
    (stateTrajectory selfRandEncodeSkip (zeroCellState n) (extendInputs ω) m j : ℝ) =
      skipLoad j m ω := by
  have haux : ∀ t (ht : t ≤ m),
      skipChain t (fun i : Fin t ↦ ω (Fin.castLE ht i)) = skipSeqState (extendInputs ω) t ∧
      skipLoad j t (fun i : Fin t ↦ ω (Fin.castLE ht i)) =
        (stateTrajectory selfRandEncodeSkip (zeroCellState n) (extendInputs ω) t j : ℝ) := by
    intro t ht
    induction t with
    | zero => simp [skipChain, skipSeqState, skipLoad]
    | succ t ih =>
      obtain ⟨ihc, ihl⟩ := ih (Nat.le_of_succ_le ht)
      have hinit : Fin.init (fun i : Fin (t + 1) ↦ ω (Fin.castLE ht i)) =
          fun i : Fin t ↦ ω (Fin.castLE (Nat.le_of_succ_le ht) i) := rfl
      have hlast : ω (Fin.castLE ht (Fin.last t)) = extendInputs ω t := by
        rw [extendInputs_of_lt ω ht]; rfl
      exact ⟨by rw [skipChain, hinit, hlast, ihc, skipSeqState],
        by rw [skipLoad, hinit, hlast, ihc, ihl, stateTrajectory_selfRandEncodeSkip_succ_apply]⟩
  exact (haux m le_rfl).2.symm

private def skipOp {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (h : ZMod n × ZMod n → ℝ)
    (z : ZMod n × ZMod n) : ℝ :=
  ∑ x : ZMod n, p x * h (skipStateStep z x)

private def skipTransK {n : ℕ} [NeZero n] (p : ZMod n → ℝ) :
    ℕ → ZMod n × ZMod n → ZMod n × ZMod n → ℝ
  | 0, z, z' => if z = z' then 1 else 0
  | k + 1, z, z' => ∑ x : ZMod n, p x * skipTransK p k (skipStateStep z x) z'

private theorem skipTransK_nonneg {n : ℕ} [NeZero n] {p : ZMod n → ℝ} (hp : ∀ x, 0 ≤ p x)
    (k : ℕ) (z z' : ZMod n × ZMod n) : 0 ≤ skipTransK p k z z' := by
  induction k generalizing z with
  | zero => dsimp [skipTransK]; split_ifs <;> norm_num
  | succ k ih => exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (ih (skipStateStep z x))

private theorem skipTransK_sum_eq_one {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (k : ℕ) (z : ZMod n × ZMod n) :
    ∑ z' : ZMod n × ZMod n, skipTransK p k z z' = 1 := by
  induction k generalizing z with
  | zero => simp [skipTransK]
  | succ k ih =>
    dsimp [skipTransK]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ih, mul_one, hp_sum]

private theorem skipTransK_add {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (a b : ℕ)
    (z z'' : ZMod n × ZMod n) :
    skipTransK p (a + b) z z'' =
      ∑ z' : ZMod n × ZMod n, skipTransK p a z z' * skipTransK p b z' z'' := by
  induction a generalizing z with
  | zero => rw [zero_add]; simp [skipTransK, ite_mul]
  | succ a ih =>
    rw [Nat.succ_add, skipTransK]; simp_rw [ih]
    have hswap : ∀ x : ZMod n,
        p x * ∑ z' : ZMod n × ZMod n,
            skipTransK p a (skipStateStep z x) z' * skipTransK p b z' z'' =
          ∑ z' : ZMod n × ZMod n,
            (p x * skipTransK p a (skipStateStep z x) z') * skipTransK p b z' z'' := fun x ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ ↦ by ring
    simp_rw [hswap]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_; rw [skipTransK, Finset.sum_mul]

private theorem iterate_skipOp_eq {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (h : ZMod n × ZMod n → ℝ)
    (k : ℕ) (z : ZMod n × ZMod n) :
    (skipOp p)^[k] h z = ∑ z' : ZMod n × ZMod n, skipTransK p k z z' * h z' := by
  induction k generalizing z with
  | zero => simp [skipTransK]
  | succ k ih =>
    rw [Function.iterate_succ_apply', skipOp]; simp_rw [ih]
    have hswap : ∀ x : ZMod n,
        p x * ∑ z' : ZMod n × ZMod n, skipTransK p k (skipStateStep z x) z' * h z' =
          ∑ z' : ZMod n × ZMod n, (p x * skipTransK p k (skipStateStep z x) z') * h z' := fun x ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ ↦ by ring
    simp_rw [hswap]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_; rw [skipTransK, Finset.sum_mul]

private theorem sum_stationary_skipOp {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (h : ZMod n × ZMod n → ℝ) :
    ∑ z : ZMod n × ZMod n, skipStationaryWeight p z * skipOp p h z =
      ∑ z : ZMod n × ZMod n, skipStationaryWeight p z * h z := by
  have hop_eq : ∀ z : ZMod n × ZMod n, skipOp p h z =
      ∑ z' : ZMod n × ZMod n, skipTransitionKernel p z.1 z.2 z'.1 z'.2 * h z' := fun z ↦ by
    rw [skipOp]; simp_rw [skipTransitionKernel_eq]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; unfold skipStateStep; split_ifs with hx
    · subst hx; simp [ite_mul]
    · have : ∀ r₁ : ZMod n, (if r₁ = z.2 + 1 then p x₁ else 0) * h (x₁, r₁) =
          if r₁ = z.2 + 1 then p x₁ * h (x₁, r₁) else 0 := fun r₁ ↦ by split_ifs <;> ring
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hop_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  have hfac : (∑ z : ZMod n × ZMod n,
      skipStationaryWeight p z * (skipTransitionKernel p z.1 z.2 z'.1 z'.2 * h z')) =
      (∑ z : ZMod n × ZMod n, skipStationaryWeight p z * skipTransitionKernel p z.1 z.2 z'.1 z'.2) *
        h z' := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hfac, Fintype.sum_prod_type, selfRandEncodeSkip_stationary hp_sum z'.1 z'.2]

private theorem sum_stationary_iterate_skipOp {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (k : ℕ) (h : ZMod n × ZMod n → ℝ) :
    ∑ z : ZMod n × ZMod n, skipStationaryWeight p z * (skipOp p)^[k] h z =
      ∑ z : ZMod n × ZMod n, skipStationaryWeight p z * h z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', sum_stationary_skipOp hp_sum, ih]

private def skipWriteMean {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (j : Fin n)
    (z : ZMod n × ZMod n) : ℝ :=
  ∑ x : ZMod n, p x * skipWriteInc j z x

private noncomputable def skipStationaryMean (n : ℕ) [NeZero n] (p : ZMod n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * (1 - ∑ x : ZMod n, p x ^ 2)

private theorem sum_stationary_skipWriteMean {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) :
    ∑ z : ZMod n × ZMod n, skipStationaryWeight p z * skipWriteMean p j z =
      skipStationaryMean n p := by
  rw [Fintype.sum_prod_type]
  have hrew : (∑ x₀ : ZMod n, ∑ r₀ : ZMod n,
        skipStationaryWeight p (x₀, r₀) * skipWriteMean p j (x₀, r₀)) =
      ∑ x₀ : ZMod n, ∑ r₀ : ZMod n, ∑ x₁ : ZMod n,
        if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
        then skipStationaryWeight p (x₀, r₀) * p x₁ else 0 := by
    refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [skipWriteMean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ ↦ by dsimp [skipWriteInc]; split_ifs <;> ring
  rw [hrew]; exact selfRandEncodeSkip_stationary_writeProb hp_sum j

private theorem skipWriteMean_mem_Icc {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) (z : ZMod n × ZMod n) :
    0 ≤ skipWriteMean p j z ∧ skipWriteMean p j z ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x)
    (by dsimp [skipWriteInc]; split_ifs <;> norm_num), ?_⟩
  calc skipWriteMean p j z
      ≤ ∑ x : ZMod n, p x * 1 := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (by dsimp [skipWriteInc]; split_ifs <;> norm_num) (hp x)
    _ = 1 := by simp [hp_sum]

private theorem skipStationaryMean_mem_Icc_inv {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : ZMod n, p x = 1) :
    0 ≤ skipStationaryMean n p ∧ skipStationaryMean n p ≤ 1 / (n : ℝ) := by
  have hnonneg : 0 ≤ skipStationaryMean n p := by
    rw [← sum_stationary_skipWriteMean hp_sum ⟨0, NeZero.pos n⟩]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (div_nonneg (hp z.1) (Nat.cast_nonneg n)) (skipWriteMean_mem_Icc hp hp_sum _ z).1
  have hsq : 0 ≤ ∑ x : ZMod n, p x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (p x)
  have hn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  dsimp [skipStationaryMean]; exact ⟨hnonneg, by nlinarith⟩

/-! ### Doeblin Minorization and Oscillation Contraction -/

private theorem exists_nonrepeat_walk {n : ℕ} (S : Finset (ZMod n)) (hS : 3 ≤ S.card) :
    ∀ (Δ : ℕ) (hΔ : 2 ≤ Δ) (x₁ : ZMod n) {x₂ : ZMod n}, x₂ ∈ S →
      ∃ w : Fin Δ → ZMod n, (∀ i, w i ∈ S) ∧ w ⟨0, by omega⟩ ≠ x₁ ∧
        (∀ i : ℕ, ∀ (hi : i + 1 < Δ), w ⟨i + 1, hi⟩ ≠ w ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        w ⟨Δ - 1, by omega⟩ = x₂ := by
  intro Δ hΔ
  induction Δ, hΔ using Nat.le_induction with
  | base =>
    intro x₁ x₂ hx₂
    have hcard : 1 ≤ ((S.erase x₁).erase x₂).card := by
      have := Finset.pred_card_le_card_erase (s := S) (a := x₁)
      have := Finset.pred_card_le_card_erase (s := S.erase x₁) (a := x₂); omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase x₁).erase x₂).card)
    have hu1 := (Finset.mem_erase.mp hu).1
    have hu2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huS := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    refine ⟨fun i : Fin 2 ↦ if i.val = 0 then u else x₂,
      fun i ↦ by fin_cases i <;> simp [huS, hx₂], by simp [hu2],
      fun i hi ↦ ?_, by simp⟩
    have hi0 : i = 0 := by omega
    subst hi0; change x₂ ≠ u; exact hu1.symm
  | succ Δ hΔ ih =>
    intro x₁ x₂ hx₂
    have hcard : 1 ≤ (S.erase x₁).card := by
      have := Finset.pred_card_le_card_erase (s := S) (a := x₁); omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x₁).card)
    have huS : u ∈ S := (Finset.mem_erase.mp hu).2
    have hu1 : u ≠ x₁ := (Finset.mem_erase.mp hu).1
    obtain ⟨w', hw'S, hw'0, hw'step, hw'last⟩ := ih u hx₂
    have hΔ0 : 0 < Δ := by omega
    have hΔ1 : Δ - 1 < Δ := by omega
    refine ⟨Fin.cons u w', fun i ↦ Fin.cases huS hw'S i,
      by simpa using hu1, fun i hi ↦ ?_, ?_⟩
    · rcases i with _ | i
      · have hidx1 : (⟨0 + 1, hi⟩ : Fin (Δ + 1)) = (⟨0, hΔ0⟩ : Fin Δ).succ := rfl
        have hidx0 : (⟨0, Nat.lt_of_succ_lt hi⟩ : Fin (Δ + 1)) = 0 := rfl
        rw [hidx1, Fin.cons_succ, hidx0, Fin.cons_zero]
        exact hw'0
      · have hi' : i + 1 < Δ := by omega
        have hidx1 : (⟨i + 1 + 1, hi⟩ : Fin (Δ + 1)) = (⟨i + 1, hi'⟩ : Fin Δ).succ := rfl
        have hidx0 : (⟨i + 1, Nat.lt_of_succ_lt hi⟩ : Fin (Δ + 1)) =
            (⟨i, Nat.lt_of_succ_lt hi'⟩ : Fin Δ).succ := rfl
        rw [hidx1, Fin.cons_succ, hidx0, Fin.cons_succ]
        exact hw'step i hi'
    · have hidx : (⟨Δ + 1 - 1, Nat.sub_lt (Nat.succ_pos Δ) (by decide)⟩ : Fin (Δ + 1)) =
          (⟨Δ - 1, hΔ1⟩ : Fin Δ).succ := Fin.ext (by dsimp; omega)
      rw [hidx, Fin.cons_succ]
      exact hw'last

private def foldSkipStateStep {n : ℕ} (z : ZMod n × ZMod n) :
    ∀ k : ℕ, (Fin k → ZMod n) → ZMod n × ZMod n
  | 0, _ => z
  | k + 1, w => foldSkipStateStep (skipStateStep z (w 0)) k (Fin.tail w)

private theorem prod_le_skipTransK_fold {n : ℕ} [NeZero n] {p : ZMod n → ℝ} (hp : ∀ x, 0 ≤ p x)
    (k : ℕ) (z : ZMod n × ZMod n) (w : Fin k → ZMod n) :
    ∏ i : Fin k, p (w i) ≤ skipTransK p k z (foldSkipStateStep z k w) := by
  induction k generalizing z with
  | zero => simp [foldSkipStateStep, skipTransK]
  | succ k ih =>
    rw [Fin.prod_univ_succ, foldSkipStateStep, skipTransK]
    have hterm := mul_le_mul_of_nonneg_left (ih (skipStateStep z (w 0)) (Fin.tail w)) (hp (w 0))
    refine hterm.trans (Finset.single_le_sum
      (f := fun x ↦ p x * skipTransK p k (skipStateStep z x)
        (foldSkipStateStep (skipStateStep z (w 0)) k (Fin.tail w)))
      (fun x _ ↦ mul_nonneg (hp x) (skipTransK_nonneg hp k _ _)) (Finset.mem_univ (w 0)))

private theorem pow_le_prod_fin {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (f : Fin k → ℝ)
    (hf : ∀ i, c ≤ f i) : c ^ k ≤ ∏ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Fin.prod_univ_succ]
    exact mul_le_mul (hf 0) (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ) (pow_nonneg hc k)
      (le_trans hc (hf 0))

private theorem foldSkipStateStep_nonrepeat {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (z : ZMod n × ZMod n)
    (w : Fin k → ZMod n) (hw0 : w ⟨0, by omega⟩ ≠ z.1)
    (hw : ∀ i : ℕ, ∀ (hi : i + 1 < k), w ⟨i + 1, hi⟩ ≠ w ⟨i, Nat.lt_of_succ_lt hi⟩) :
    foldSkipStateStep z k w = (w ⟨k - 1, by omega⟩, z.2 + (k : ZMod n)) := by
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    have hw0' : w 0 ≠ z.1 := hw0
    have h0 : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]; dsimp [foldSkipStateStep]
    rw [skipStateStep, ite_eq_right_iff.mpr fun h ↦ absurd h hw0']; simp
  | succ k hk ih =>
    rw [foldSkipStateStep]
    have hw0' : w 0 ≠ z.1 := hw0
    have h1 : skipStateStep z (w 0) = (w 0, z.2 + 1) := by
      rw [skipStateStep, ite_eq_right_iff.mpr fun h ↦ absurd h hw0']
    rw [h1, ih (w 0, z.2 + 1) (Fin.tail w) (hw 0 (by omega)) fun i hi ↦ hw (i + 1) (by omega)]
    ext
    · exact congrArg w (Fin.ext (by dsimp; omega))
    · simp [Nat.cast_add]; ring

private theorem foldSkipStateStep_const {n : ℕ} (k : ℕ) (z : ZMod n × ZMod n) :
    foldSkipStateStep z k (fun _ ↦ z.1) = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [foldSkipStateStep, show skipStateStep z z.1 =
    z by simp [skipStateStep]]; exact ih

private theorem doeblin_minorization {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (S : Finset (ZMod n)) (hS_mem : ∀ u ∈ S, 0 < p u)
    (hS_card : 3 ≤ S.card) (hS_ne : S.Nonempty) :
    let K := 2 * n + 2
    let c₀ := (S.inf' hS_ne p) ^ K
    0 < c₀ ∧ ∀ z₁ : ZMod n × ZMod n, ∀ z₂ ∈ S ×ˢ (Finset.univ : Finset (ZMod n)),
      c₀ ≤ skipTransK p K z₁ z₂ := by
  intro K c₀
  let pMin := S.inf' hS_ne p
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hS_ne).mpr hS_mem
  refine ⟨pow_pos hpMin_pos K, fun z₁ z₂ hz₂ ↦ ?_⟩
  have hz₂S : z₂.1 ∈ S := (Finset.mem_product.mp hz₂).1
  have hn_ge : 3 ≤ n := by have := hS_card.trans (Finset.card_le_univ S); rwa [ZMod.card n] at this
  let δ := (z₂.2 - z₁.2).val
  have hδ_lt : δ < n := ZMod.val_lt _
  let Δ := if 2 ≤ δ then δ else δ + n
  have hΔ_ge : 2 ≤ Δ := by dsimp [Δ]; split_ifs <;> omega
  have hΔ_le : Δ ≤ K := by dsimp [Δ, K]; split_ifs <;> omega
  have hΔ_mod : (Δ : ZMod n) = z₂.2 - z₁.2 := by
    have hδ_cast : (δ : ZMod n) = z₂.2 - z₁.2 := ZMod.natCast_zmod_val _
    dsimp [Δ]; split_ifs <;> [exact hδ_cast;
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, hδ_cast]]
  obtain ⟨w, hwS, hw0, hwstep, hwlast⟩ := exists_nonrepeat_walk S hS_card Δ hΔ_ge z₁.1 hz₂S
  have hwalk_end : foldSkipStateStep z₁ Δ w = z₂ := by
    rw [foldSkipStateStep_nonrepeat Δ (by omega) z₁ w hw0 hwstep, hwlast, hΔ_mod]
    ext <;> [rfl; ring]
  have htrans1 : pMin ^ Δ ≤ skipTransK p Δ z₁ z₂ :=
    (pow_le_prod_fin (le_of_lt hpMin_pos) (fun i ↦ p (w i)) fun i ↦ Finset.inf'_le p (hwS i)).trans
      ((prod_le_skipTransK_fold hp Δ z₁ w).trans_eq (by rw [hwalk_end]))
  have htrans2 : pMin ^ (K - Δ) ≤ skipTransK p (K - Δ) z₂ z₂ :=
    ((pow_le_pow_left₀ (le_of_lt hpMin_pos) (Finset.inf'_le p hz₂S) (K - Δ)).trans_eq
      (by simp)).trans ((prod_le_skipTransK_fold hp (K - Δ) z₂ (fun _ ↦ z₂.1)).trans_eq
      (by rw [foldSkipStateStep_const]))
  have hsplit : Δ + (K - Δ) = K := by omega
  rw [← hsplit, skipTransK_add]
  refine ((by rw [← pow_add, hsplit] : c₀ = pMin ^ Δ * pMin ^ (K - Δ)).trans_le
    (mul_le_mul htrans1 htrans2 (by positivity) (skipTransK_nonneg hp Δ z₁ z₂))).trans ?_
  exact Finset.single_le_sum (f := fun z' ↦ skipTransK p Δ z₁ z' * skipTransK p (K - Δ) z' z₂)
    (fun z' _ ↦ mul_nonneg (skipTransK_nonneg hp Δ z₁ z') (skipTransK_nonneg hp (K - Δ) z' z₂))
    (Finset.mem_univ z₂)

private theorem skipTransK_eq_zero_off_support {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (S : Finset (ZMod n)) (hS_zero : ∀ u, u ∉ S → p u = 0)
    (k : ℕ) (hk : 1 ≤ k) (z₁ z₂ : ZMod n × ZMod n) (hz₂ : z₂.1 ∉ S) :
    skipTransK p k z₁ z₂ = 0 := by
  induction k, hk using Nat.le_induction generalizing z₁ with
  | base =>
    dsimp [skipTransK]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · have hneq : skipStateStep z₁ x ≠ z₂ := fun heq ↦ by
        dsimp [skipStateStep] at heq; split_ifs at heq with h <;>
          [exact hz₂ (heq ▸ h ▸ hx); exact hz₂ (heq ▸ hx)]
      simp [ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
    · simp [hS_zero x hx]
  | succ k hk ih =>
    dsimp [skipTransK]; exact Finset.sum_eq_zero fun x _ ↦ by rw [ih (skipStateStep z₁ x), mul_zero]

private theorem iterate_skipOp_sub_const_le {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : ZMod n, p x = 1)
    (μ B : ℝ) (k : ℕ) (f : ZMod n × ZMod n → ℝ)
    (hf : ∀ z, |f z - μ| ≤ B) (z : ZMod n × ZMod n) :
    |(skipOp p)^[k] f z - μ| ≤ B := by
  rw [iterate_skipOp_eq]
  have h1 : (∑ z' : ZMod n × ZMod n, skipTransK p k z z' * f z') - μ =
      ∑ z' : ZMod n × ZMod n, skipTransK p k z z' * (f z' - μ) := by
    have hsum : ∑ z' : ZMod n × ZMod n, skipTransK p k z z' * μ = μ := by
      rw [← Finset.sum_mul, skipTransK_sum_eq_one hp_sum k z, one_mul]
    conv_lhs => rw [← hsum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z' _ ↦ by ring
  rw [h1]
  calc |∑ z', skipTransK p k z z' * (f z' - μ)|
      ≤ ∑ z', |skipTransK p k z z' * (f z' - μ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z', skipTransK p k z z' * |f z' - μ| :=
        Finset.sum_congr rfl fun z' _ ↦ by rw [abs_mul, abs_of_nonneg (skipTransK_nonneg hp k z z')]
    _ ≤ ∑ z', skipTransK p k z z' * B := Finset.sum_le_sum fun z' _ ↦
        mul_le_mul_of_nonneg_left (hf z') (skipTransK_nonneg hp k z z')
    _ = B := by rw [← Finset.sum_mul, skipTransK_sum_eq_one hp_sum k z, one_mul]

private theorem osc_contraction {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : ZMod n, p x = 1)
    (S : Finset (ZMod n)) (hS_mem : ∀ u ∈ S, 0 < p u) (hS_zero : ∀ u, u ∉ S → p u = 0)
    (hS_card : 3 ≤ S.card) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (j : Fin n) (r : ℕ) (z : ZMod n × ZMod n),
        |(skipOp p)^[r] (skipWriteMean p j) z - skipStationaryMean n p| ≤
          ρ ^ (r / (2 * n + 2)) := by
  let K : ℕ := 2 * n + 2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let E := S ×ˢ (Finset.univ : Finset (ZMod n))
  let c₀ : ℝ := (S.inf' hS_ne p) ^ K
  let ρ : ℝ := 1 - (E.card : ℝ) * c₀
  obtain ⟨hc₀_pos, hc₀⟩ := doeblin_minorization hp S hS_mem hS_card hS_ne
  have hE_ne : E.Nonempty := hS_ne.product Finset.univ_nonempty
  have hE_sum_le : (E.card : ℝ) * c₀ ≤ 1 := by
    calc (E.card : ℝ) * c₀ = ∑ _ ∈ E, c₀ := by simp
      _ ≤ ∑ z₂ ∈ E, skipTransK p K (0, 0) z₂ := Finset.sum_le_sum fun z₂ hz₂ ↦ hc₀ (0, 0) z₂ hz₂
      _ ≤ ∑ z₂ : ZMod n × ZMod n, skipTransK p K (0, 0) z₂ :=
          Finset.sum_le_univ_sum_of_nonneg fun z₂ ↦ skipTransK_nonneg hp K (0, 0) z₂
      _ = 1 := skipTransK_sum_eq_one hp_sum K (0, 0)
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr hE_sum_le
  have hρ1 : ρ < 1 := by
    have : 0 < (E.card : ℝ) * c₀ := mul_pos (Nat.cast_pos.mpr hE_ne.card_pos) hc₀_pos
    dsimp [ρ]; linarith
  refine ⟨ρ, hρ0, hρ1, fun j ↦ ?_⟩
  let h := skipWriteMean p j
  let μ := skipStationaryMean n p
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hE_supp (z₁ : ZMod n × ZMod n) : ∑ z₂ ∈ E, skipTransK p K z₁ z₂ = 1 := by
    rw [← skipTransK_sum_eq_one hp_sum K z₁]
    exact Finset.sum_subset (Finset.subset_univ E) fun z₂ _ hz₂ ↦ skipTransK_eq_zero_off_support S
      hS_zero K hK_pos z₁ z₂ fun hm ↦ hz₂ (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩)
  have hstep_osc (f : ZMod n × ZMod n → ℝ) (z₁ w₁ : ZMod n × ZMod n) :
      |(skipOp p)^[K] f z₁ - (skipOp p)^[K] f w₁| ≤ ρ * (E.sup' hE_ne f - E.inf' hE_ne f) := by
    have hexpr (u₁ : ZMod n × ZMod n) : (skipOp p)^[K] f u₁ = c₀ * (∑ z₂ ∈ E, f z₂) +
        ∑ z₂ ∈ E, (skipTransK p K u₁ z₂ - c₀) * f z₂ := by
      rw [iterate_skipOp_eq]
      have hsup : ∑ z₂, skipTransK p K u₁ z₂ * f z₂ = ∑ z₂ ∈ E, skipTransK p K u₁ z₂ * f z₂ :=
        (Finset.sum_subset (Finset.subset_univ E) fun z₂ _ hz₂ ↦ by
          rw [skipTransK_eq_zero_off_support S hS_zero K hK_pos u₁ z₂
            fun hm ↦ hz₂ (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩), zero_mul]).symm
      rw [hsup, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z₂ _ ↦ by ring
    have hbounds (u₁ : ZMod n × ZMod n) :
        ρ * E.inf' hE_ne f ≤ ∑ z₂ ∈ E, (skipTransK p K u₁ z₂ - c₀) * f z₂ ∧
          ∑ z₂ ∈ E, (skipTransK p K u₁ z₂ - c₀) * f z₂ ≤ ρ * E.sup' hE_ne f := by
      have hsum_w : ∑ z₂ ∈ E, (skipTransK p K u₁ z₂ - c₀) = ρ := by
        rw [Finset.sum_sub_distrib, hE_supp u₁, Finset.sum_const, nsmul_eq_mul]
      refine ⟨?_, ?_⟩ <;> rw [← hsum_w, Finset.sum_mul] <;> exact Finset.sum_le_sum fun z₂ hz₂ ↦
        mul_le_mul_of_nonneg_left
          (by first | exact Finset.inf'_le f hz₂ | exact Finset.le_sup' f hz₂)
          (sub_nonneg.mpr (hc₀ u₁ z₂ hz₂))
    rw [hexpr z₁, hexpr w₁, show ∀ a b c : ℝ, (a + b) - (a + c) = b - c by intros; ring, abs_le]
    constructor <;> linarith [hbounds z₁, hbounds w₁]
  have hosc_decay (s : ℕ) :
      E.sup' hE_ne ((skipOp p)^[K * s] h) - E.inf' hE_ne ((skipOp p)^[K * s] h) ≤ ρ ^ s := by
    induction s with
    | zero =>
      simp only [mul_zero, Function.iterate_zero, id_eq, pow_zero]
      obtain ⟨z₁, _, h1⟩ := Finset.exists_mem_eq_sup' hE_ne h
      obtain ⟨z₂, _, h2⟩ := Finset.exists_mem_eq_inf' hE_ne h
      rw [h1, h2]; linarith [skipWriteMean_mem_Icc hp hp_sum j z₁,
        skipWriteMean_mem_Icc hp hp_sum j z₂]
    | succ s ih =>
      rw [Nat.mul_succ, add_comm (K * s) K, Function.iterate_add_apply]
      let g := (skipOp p)^[K] ((skipOp p)^[K * s] h)
      obtain ⟨z₁, _, h1⟩ := Finset.exists_mem_eq_sup' hE_ne g
      obtain ⟨z₂, _, h2⟩ := Finset.exists_mem_eq_inf' hE_ne g
      rw [h1, h2]; exact (((le_abs_self _).trans (hstep_osc _ z₁ z₂)).trans
        (mul_le_mul_of_nonneg_left ih hρ0)).trans_eq (by ring)
  have hblock (s : ℕ) (z : ZMod n × ZMod n) : |(skipOp p)^[K * s] h z - μ| ≤ ρ ^ s := by
    rcases s with _ | s
    · simp only [mul_zero, Function.iterate_zero, id_eq, pow_zero]
      have hinv_le : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]; exact_mod_cast NeZero.pos n
      rw [abs_le]; constructor <;> linarith [skipWriteMean_mem_Icc hp hp_sum j z,
        skipStationaryMean_mem_Icc_inv hp hp_sum]
    · rw [Nat.mul_succ, add_comm (K * s) K, Function.iterate_add_apply]
      let g := (skipOp p)^[K] ((skipOp p)^[K * s] h)
      have hpair : ∀ w ∈ E, |g z - g w| ≤ ρ ^ (s + 1) := fun w _ ↦
        (hstep_osc ((skipOp p)^[K * s] h) z w).trans
          ((mul_le_mul_of_nonneg_left (hosc_decay s) hρ0).trans_eq (by ring))
      have hpi_sum : ∑ w ∈ E, skipStationaryWeight p w = 1 := by
        calc ∑ w ∈ E, skipStationaryWeight p w
            = ∑ x ∈ S, ∑ _ : ZMod n, p x / (n : ℝ) := by
                rw [Finset.sum_product]; simp_rw [skipStationaryWeight_eq]
          _ = ∑ x ∈ S, p x := Finset.sum_congr rfl fun x _ ↦ by
                simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
                have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); field_simp [hn0]
          _ = 1 := by rw [Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hS_zero x hx,
            hp_sum]
      have hpi_mean : ∑ w ∈ E, skipStationaryWeight p w * g w = μ := by
        have heq : ∑ w ∈ E, skipStationaryWeight p w * g w = ∑ w, skipStationaryWeight p w * g w :=
          Finset.sum_subset (Finset.subset_univ E) fun w _ hw ↦ by
            have hw1 : w.1 ∉ S := fun hm ↦ hw (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩)
            rw [skipStationaryWeight_eq, hS_zero w.1 hw1, zero_div, zero_mul]
        rw [heq]; dsimp only [g]
        rw [← Function.iterate_add_apply, sum_stationary_iterate_skipOp hp_sum,
          sum_stationary_skipWriteMean hp_sum j]
      have hdiff_eq : g z - μ = ∑ w ∈ E, skipStationaryWeight p w * (g z - g w) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpi_sum, one_mul, hpi_mean]
      rw [hdiff_eq]
      calc |∑ w ∈ E, skipStationaryWeight p w * (g z - g w)|
          ≤ ∑ w ∈ E, |skipStationaryWeight p w * (g z - g w)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w ∈ E, skipStationaryWeight p w * |g z - g w| := Finset.sum_congr rfl fun w _ ↦ by
            rw [skipStationaryWeight_eq, abs_mul,
              abs_of_nonneg (div_nonneg (hp w.1) (Nat.cast_nonneg n))]
        _ ≤ ∑ w ∈ E, skipStationaryWeight p w * ρ ^ (s + 1) := Finset.sum_le_sum fun w hw ↦
            mul_le_mul_of_nonneg_left (hpair w hw)
              (by rw [skipStationaryWeight_eq]; exact div_nonneg (hp w.1) (Nat.cast_nonneg n))
        _ = ρ ^ (s + 1) := by rw [← Finset.sum_mul, hpi_sum, one_mul]
  intro r z
  conv_lhs =>
    rw [show r = r % K + K * (r / K) by have := Nat.div_add_mod r K; omega,
      Function.iterate_add_apply]
  exact iterate_skipOp_sub_const_le hp hp_sum μ (ρ ^ (r / K)) (r % K)
    ((skipOp p)^[K * (r / K)] h) (hblock (r / K)) z

/-! ### Poisson Equation, Martingale MGF Bound, and Asymptotic Tail -/

private noncomputable def skipPotential {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (j : Fin n) (T₀ : ℕ)
    (z : ZMod n × ZMod n) : ℝ :=
  ∑ r ∈ Finset.range T₀, ((skipOp p)^[r] (skipWriteMean p j) z - skipStationaryMean n p)

private noncomputable def skipMartingaleDiff {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (j : Fin n)
    (T₀ : ℕ) (z : ZMod n × ZMod n) (x : ZMod n) : ℝ :=
  skipWriteInc j z x - skipWriteMean p j z +
    skipPotential p j T₀ (skipStateStep z x) - skipOp p (skipPotential p j T₀) z

private noncomputable def skipMartingale {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (j : Fin n)
    (T₀ : ℕ) : (t : ℕ) → (Fin t → ZMod n) → ℝ
  | 0, _ => 0
  | t + 1, η => skipMartingale p j T₀ t (Fin.init η) +
      skipMartingaleDiff p j T₀ (skipChain t (Fin.init η)) (η (Fin.last t))

private noncomputable def skipPoissonRem {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (j : Fin n)
    (T₀ : ℕ) : (t : ℕ) → (Fin t → ZMod n) → ℝ
  | 0, _ => 0
  | t + 1, η => skipPoissonRem p j T₀ t (Fin.init η) +
      ((skipOp p)^[T₀] (skipWriteMean p j) (skipChain t (Fin.init η)) - skipStationaryMean n p)

private theorem skipLoad_sub_mean_eq {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) (T₀ : ℕ) :
    ∀ (t : ℕ) (η : Fin t → ZMod n),
      skipLoad j t η - (t : ℝ) * skipStationaryMean n p =
        skipMartingale p j T₀ t η +
          (skipPotential p j T₀ (0, 0) - skipPotential p j T₀ (skipChain t η)) +
          skipPoissonRem p j T₀ t η := by
  have hpoiss : ∀ z, skipPotential p j T₀ z - skipOp p (skipPotential p j T₀) z =
      skipWriteMean p j z - (skipOp p)^[T₀] (skipWriteMean p j) z := fun z ↦ by
    have hop_pot : skipOp p (skipPotential p j T₀) z = ∑ r ∈ Finset.range T₀,
        ((skipOp p)^[r + 1] (skipWriteMean p j) z - skipStationaryMean n p) := by
      rw [skipOp]; dsimp only [skipPotential]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      change skipOp p ((skipOp p)^[r] (skipWriteMean p j)) z - skipStationaryMean n p = _
      rw [← Function.iterate_succ_apply' (skipOp p) r (skipWriteMean p j)]
    rw [skipPotential, hop_pot, ← Finset.sum_sub_distrib]
    have htele : (∑ r ∈ Finset.range T₀,
        (((skipOp p)^[r] (skipWriteMean p j) z - skipStationaryMean n p) -
          ((skipOp p)^[r + 1] (skipWriteMean p j) z - skipStationaryMean n p))) =
        ∑ r ∈ Finset.range T₀,
          ((skipOp p)^[r] (skipWriteMean p j) z - (skipOp p)^[r + 1] (skipWriteMean p j) z) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [htele, Finset.sum_range_sub' (fun r ↦ (skipOp p)^[r] (skipWriteMean p j) z) T₀]; simp
  intro t η; induction t with
  | zero => simp [skipLoad, skipMartingale, skipChain, skipPoissonRem]
  | succ t ih =>
    rw [skipLoad, skipMartingale, skipChain, skipPoissonRem]
    have := ih (Fin.init η); have := hpoiss (skipChain t (Fin.init η))
    dsimp [skipMartingaleDiff]; push_cast; linarith

private theorem abs_skipPotential_le {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) (T₀ : ℕ)
    (z : ZMod n × ZMod n) : |skipPotential p j T₀ z| ≤ (T₀ : ℝ) := by
  have h1 : ∀ r, |(skipOp p)^[r] (skipWriteMean p j) z - skipStationaryMean n p| ≤ 1 := fun r ↦
    iterate_skipOp_sub_const_le hp hp_sum (skipStationaryMean n p) 1 r (skipWriteMean p j)
      (fun w ↦ by
        have hinv_le : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]; exact_mod_cast NeZero.pos n
        rw [abs_le]; constructor <;> linarith [skipWriteMean_mem_Icc hp hp_sum j w,
          skipStationaryMean_mem_Icc_inv hp hp_sum]) z
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun r _ ↦ h1 r).trans_eq (by simp))

private theorem abs_skipPoissonRem_le {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (j : Fin n) (T₀ : ℕ)
    {B : ℝ} (hB : ∀ z, |(skipOp p)^[T₀] (skipWriteMean p j) z - skipStationaryMean n p| ≤ B) :
    ∀ (t : ℕ) (η : Fin t → ZMod n), |skipPoissonRem p j T₀ t η| ≤ (t : ℝ) * B := fun t η ↦ by
  induction t with
  | zero => simp [skipPoissonRem]
  | succ t ih =>
    rw [skipPoissonRem]
    have htri := abs_add_le (skipPoissonRem p j T₀ t (Fin.init η))
      ((skipOp p)^[T₀] (skipWriteMean p j) (skipChain t (Fin.init η)) - skipStationaryMean n p)
    push_cast; linarith [ih (Fin.init η), hB (skipChain t (Fin.init η))]

private theorem skipMartingaleDiff_mean_zero_and_bound {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) (T₀ : ℕ)
    (z : ZMod n × ZMod n) :
    ∑ x : ZMod n, p x * skipMartingaleDiff p j T₀ z x = 0 ∧
      ∀ x : ZMod n, |skipMartingaleDiff p j T₀ z x| ≤ 1 + 2 * (T₀ : ℝ) := by
  constructor
  · have hsum : ∀ x, p x * skipMartingaleDiff p j T₀ z x =
        p x * skipWriteInc j z x - p x * skipWriteMean p j z +
          p x * skipPotential p j T₀ (skipStateStep z x) -
          p x * skipOp p (skipPotential p j T₀) z := fun x ↦ by dsimp [skipMartingaleDiff]; ring
    rw [Finset.sum_congr rfl fun x _ ↦ hsum x]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    dsimp [skipWriteMean, skipOp]; ring
  · intro x
    have hPV : |skipOp p (skipPotential p j T₀) z| ≤ (T₀ : ℝ) := by
      unfold skipOp
      calc |∑ y : ZMod n, p y * skipPotential p j T₀ (skipStateStep z y)|
          ≤ ∑ y : ZMod n, |p y * skipPotential p j T₀ (skipStateStep z y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : ZMod n, p y * |skipPotential p j T₀ (skipStateStep z y)| :=
            Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hp y)]
        _ ≤ ∑ y : ZMod n, p y * (T₀ : ℝ) := Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (abs_skipPotential_le hp hp_sum j T₀ _) (hp y)
        _ = (T₀ : ℝ) := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have hinc : |skipWriteInc j z x - skipWriteMean p j z| ≤ 1 := by
      have : 0 ≤ skipWriteInc j z x ∧ skipWriteInc j z x ≤ 1 := by
        dsimp [skipWriteInc]; split_ifs <;> norm_num
      rw [abs_le]; constructor <;> linarith [skipWriteMean_mem_Icc hp hp_sum j z]
    have hdiff := abs_add_le (skipWriteInc j z x - skipWriteMean p j z)
      (skipPotential p j T₀ (skipStateStep z x) - skipOp p (skipPotential p j T₀) z)
    have hV := abs_sub (skipPotential p j T₀ (skipStateStep z x))
      (skipOp p (skipPotential p j T₀) z)
    dsimp [skipMartingaleDiff]
    rw [show skipWriteInc j z x - skipWriteMean p j z +
        skipPotential p j T₀ (skipStateStep z x) - skipOp p (skipPotential p j T₀) z =
        (skipWriteInc j z x - skipWriteMean p j z) +
          (skipPotential p j T₀ (skipStateStep z x) - skipOp p (skipPotential p j T₀) z) by ring]
    linarith [abs_skipPotential_le hp hp_sum j T₀ (skipStateStep z x)]

private theorem hoeffding_zmod_mgf_le {n : ℕ} [NeZero n] (ν : Measure (ZMod n))
    [IsProbabilityMeasure ν] {f : ZMod n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmean : ∑ x : ZMod n, ν.real {x} * f x = 0)
    (hbound : ∀ x : ZMod n, |f x| ≤ B) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ x : ZMod n, ν.real {x} * Real.exp (lam * f x) ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [sum_measureReal_singleton_zmod ν]
  have hint0 : ∫ x, f x ∂ν = 0 := by
    rw [MeasureTheory.integral_fintype Integrable.of_finite]; simpa [smul_eq_mul] using hmean
  have hmgf := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    Measurable.of_discrete.aemeasurable (ae_of_all _ fun x ↦ abs_le.mp (hbound x)) hint0 hlam_pos
  have hnorm : ((‖B - -B‖₊ : ℝ) / 2) ^ 2 * lam ^ 2 / 2 = lam ^ 2 * B ^ 2 / 2 := by
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; ring
  rw [ProbabilityTheory.mgf, MeasureTheory.integral_fintype Integrable.of_finite] at hmgf
  simp only [smul_eq_mul] at hmgf; exact hmgf.trans_eq (by rw [hnorm])

private def snocEquiv {α : Type*} (t : ℕ) : ((Fin t → α) × α) ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun η := (Fin.init η, η (Fin.last t))
  left_inv p := by rcases p with ⟨η, x⟩; ext1 <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv η := Fin.snoc_init_self η

private theorem martingale_mgf_le {n : ℕ} [NeZero n] (ν : Measure (ZMod n))
    [IsProbabilityMeasure ν] (j : Fin n) (T₀ : ℕ) (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ ω : Fin m → ZMod n, (∏ i : Fin m, ν.real {ω i}) *
        Real.exp (lam * skipMartingale (fun u ↦ ν.real {u}) j T₀ m ω) ≤
      Real.exp (lam ^ 2 * (1 + 2 * (T₀ : ℝ)) ^ 2 * (m : ℝ) / 2) := by
  let p : ZMod n → ℝ := fun u ↦ ν.real {u}
  have hp : ∀ x, 0 ≤ p x := fun _ ↦ measureReal_nonneg
  have hp_sum : ∑ x : ZMod n, p x = 1 := sum_measureReal_singleton_zmod ν
  let B : ℝ := 1 + 2 * (T₀ : ℝ)
  have hB : 0 ≤ B := by positivity
  induction m with
  | zero => simp [skipMartingale]
  | succ m ih =>
    rw [← Equiv.sum_comp (snocEquiv m)]
    have hsplit : (∑ q : (Fin m → ZMod n) × ZMod n,
        (∏ i : Fin (m + 1), p (snocEquiv m q i)) *
          Real.exp (lam * skipMartingale p j T₀ (m + 1) (snocEquiv m q))) =
        ∑ η : Fin m → ZMod n,
          ((∏ i : Fin m, p (η i)) * Real.exp (lam * skipMartingale p j T₀ m η)) *
            ∑ x : ZMod n, p x * Real.exp (lam * skipMartingaleDiff p j T₀ (skipChain m η) x) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hprod : (∏ i : Fin (m + 1), p (snocEquiv m (η, x) i)) =
        (∏ i : Fin m, p (η i)) * p x := by
        dsimp [snocEquiv]
        rw [Fin.prod_univ_castSucc (fun i ↦ p (Fin.snoc (α := fun _ ↦ ZMod n) η x i))]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hmart : skipMartingale p j T₀ (m + 1) (snocEquiv m (η, x)) =
          skipMartingale p j T₀ m η + skipMartingaleDiff p j T₀ (skipChain m η) x := by
        dsimp [snocEquiv]; rw [skipMartingale, Fin.init_snoc, Fin.snoc_last]
      rw [hprod, hmart, mul_add, Real.exp_add]; ring
    rw [hsplit]
    have hinner : ∀ η : Fin m → ZMod n,
        ∑ x : ZMod n, p x * Real.exp (lam * skipMartingaleDiff p j T₀ (skipChain m η) x) ≤
          Real.exp (lam ^ 2 * B ^ 2 / 2) := fun η ↦ by
      obtain ⟨hmean, hbd⟩ := skipMartingaleDiff_mean_zero_and_bound hp hp_sum j T₀ (skipChain m η)
      exact hoeffding_zmod_mgf_le ν hB hmean hbd hlam
    calc ∑ η : Fin m → ZMod n,
          ((∏ i : Fin m, p (η i)) * Real.exp (lam * skipMartingale p j T₀ m η)) *
            ∑ x : ZMod n, p x * Real.exp (lam * skipMartingaleDiff p j T₀ (skipChain m η) x)
        ≤ ∑ η : Fin m → ZMod n, ((∏ i : Fin m, p (η i)) *
            Real.exp (lam * skipMartingale p j T₀ m η)) * Real.exp (lam ^ 2 * B ^ 2 / 2) :=
          Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (hinner η)
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hp _) (Real.exp_nonneg _))
      _ = (∑ η : Fin m → ZMod n, (∏ i : Fin m, p (η i)) *
            Real.exp (lam * skipMartingale p j T₀ m η)) * Real.exp (lam ^ 2 * B ^ 2 / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (lam ^ 2 * B ^ 2 * (m : ℝ) / 2) * Real.exp (lam ^ 2 * B ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
      _ = Real.exp (lam ^ 2 * B ^ 2 * ((m + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem martingale_tail_le {n : ℕ} [NeZero n] (ν : Measure (ZMod n))
    [IsProbabilityMeasure ν] (j : Fin n) (T₀ m : ℕ) (hm : 0 < m)
    {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {ω : Fin m → ZMod n | θ ≤ skipMartingale (fun u ↦ ν.real {u}) j T₀ m ω} ≤
      Real.exp (-θ ^ 2 / (2 * (1 + 2 * (T₀ : ℝ)) ^ 2 * (m : ℝ))) := by
  classical
  let p : ZMod n → ℝ := fun u ↦ ν.real {u}
  let B : ℝ := 1 + 2 * (T₀ : ℝ)
  have hB : 0 < B := by positivity
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let lam : ℝ := θ / (B ^ 2 * (m : ℝ))
  have hlam : 0 ≤ lam := by positivity
  let A : Set (Fin m → ZMod n) := {ω | θ ≤ skipMartingale p j T₀ m ω}
  have hprob : (Measure.pi fun _ : Fin m ↦ ν).real A =
      ∑ ω ∈ Finset.univ.filter (· ∈ A), ∏ i : Fin m, p (ω i) := by
    have hset : A = ⋃ ω ∈ (Finset.univ.filter (· ∈ A)), ({ω} : Set (Fin m → ZMod n)) := by
      ext ω; simp
    have hdisj : ((Finset.univ.filter (· ∈ A) : Finset (Fin m → ZMod n)) :
        Set (Fin m → ZMod n)).PairwiseDisjoint (fun ω ↦ ({ω} : Set (Fin m → ZMod n))) :=
      fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv
    conv_lhs => rw [measureReal_def, hset,
      measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete]
    rw [ENNReal.toReal_sum fun ω _ ↦ measure_ne_top _ _]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  have hmarkov : (Measure.pi fun _ : Fin m ↦ ν).real A * Real.exp (lam * θ) ≤
      Real.exp (lam ^ 2 * B ^ 2 * (m : ℝ) / 2) := by
    rw [hprob, Finset.sum_mul]
    calc ∑ ω ∈ Finset.univ.filter (· ∈ A), (∏ i : Fin m, p (ω i)) * Real.exp (lam * θ)
        ≤ ∑ ω ∈ Finset.univ.filter (· ∈ A),
            (∏ i : Fin m, p (ω i)) * Real.exp (lam * skipMartingale p j T₀ m ω) :=
          Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hlam))
            (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
      _ ≤ ∑ ω : Fin m → ZMod n,
            (∏ i : Fin m, p (ω i)) * Real.exp (lam * skipMartingale p j T₀ m ω) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) (Real.exp_nonneg _)
      _ ≤ Real.exp (lam ^ 2 * B ^ 2 * (m : ℝ) / 2) := martingale_mgf_le ν j T₀ m hlam
  refine ((le_div_iff₀ (Real.exp_pos (lam * θ))).mpr hmarkov).trans_eq ?_
  rw [← Real.exp_sub]; congr 1
  dsimp [lam]; have hB0 : B ≠ 0 := ne_of_gt hB; have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_real
  field_simp [hB0, hm0]; ring

private theorem eventually_const_mul_log_add_le_rpow (C1 C2 : ℝ) (hC1 : 0 ≤ C1) :
    ∀ᶠ q : ℕ in atTop, C1 * Real.log (q : ℝ) + C2 ≤ (q : ℝ) ^ (1 / 12 : ℝ) := by
  have hev_real : ∀ᶠ x : ℝ in atTop, C1 * Real.log x + C2 ≤ x ^ (1 / 12 : ℝ) := by
    have hlog := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)
    have h1 : ∀ᶠ x : ℝ in atTop, C1 * Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 12 : ℝ) := by
      rcases eq_or_lt_of_le hC1 with rfl | hpos
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [zero_mul]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      · filter_upwards [hlog.bound (by positivity : 0 < (1 / 2 : ℝ) / C1),
          eventually_ge_atTop (1 : ℝ)] with x hx hx1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
        have := mul_le_mul_of_nonneg_left hx hC1
        rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)] at this
    have h2 : ∀ᶠ x : ℝ in atTop, C2 ≤ (1 / 2 : ℝ) * x ^ (1 / 12 : ℝ) :=
      (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12))).eventually_ge_atTop C2
    filter_upwards [h1, h2] with x hx1 hx2; linarith
  exact tendsto_natCast_atTop_atTop.eventually hev_real

private theorem tendsto_pow_mul_exp_neg_sixth_zero {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Tendsto (fun q : ℕ ↦ (q : ℝ) ^ d *
      ((n : ℝ) * Real.exp (-(q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ))))) atTop (nhds 0) := by
  have hb : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 * (d : ℝ)) (1 / (8 * (n : ℝ))) hb
  have hcomp := ((hbase.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6))).const_mul
    (n : ℝ)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  dsimp [Function.comp]
  have hpow : ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (6 * (d : ℝ)) = (q : ℝ) ^ d := by
    rw [← Real.rpow_mul (le_of_lt hq_pos), show (1 / 6 : ℝ) * (6 * (d : ℝ)) = (d : ℝ) by ring,
      Real.rpow_natCast]
  rw [hpow, show -(1 / (8 * (n : ℝ))) * (q : ℝ) ^ (1 / 6 : ℝ) =
    -(q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ)) by ring]; ring

private theorem selfRandSkip_eventually_poly_of_three_le_card {n : ℕ} [NeZero n]
    (ν : Measure (ZMod n)) [IsProbabilityMeasure ν] (hcard : 3 ≤ (supportZMod ν).card) (d : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      1 - 1 / (q : ℝ) ^ d ≤
        (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget n (q : ℝ)⌉₊ ↦ ν).real
          {ω | IsWithinCapacity q (stateTrajectory selfRandEncodeSkip (zeroCellState n)
            (extendInputs ω) ⌈selfRandRewriteTarget n (q : ℝ)⌉₊)} := by
  let p : ZMod n → ℝ := fun u ↦ ν.real {u}
  have hp : ∀ x, 0 ≤ p x := fun _ ↦ measureReal_nonneg
  have hp_sum : ∑ x : ZMod n, p x = 1 := sum_measureReal_singleton_zmod ν
  have hS_mem : ∀ u ∈ supportZMod ν, 0 < p u := fun u hu ↦ by
    rw [supportZMod, Finset.mem_filter] at hu; exact hu.2
  have hS_zero : ∀ u, u ∉ supportZMod ν → p u = 0 := fun u hu ↦ by
    rw [supportZMod, Finset.mem_filter] at hu
    exact le_antisymm (not_lt.mp fun hlt ↦ hu ⟨Finset.mem_univ u, hlt⟩) measureReal_nonneg
  let K : ℕ := 2 * n + 2
  obtain ⟨ρ, hρ0, hρ1, hosc⟩ := osc_contraction hp hp_sum (supportZMod ν) hS_mem hS_zero hcard
  let ρ' : ℝ := max ρ (1 / 2)
  have hρ_le : ρ ≤ ρ' := le_max_left _ _
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hneglog_pos : 0 < -Real.log ρ' :=
    neg_pos.mpr (Real.log_neg hρ'_pos (max_lt hρ1 (by norm_num)))
  let C1 : ℝ := 2 * (K : ℝ) * (2 / (-Real.log ρ'))
  let C2 : ℝ := 1 + 4 * (K : ℝ)
  have hev_log := eventually_const_mul_log_add_le_rpow C1 C2 (by positivity)
  have hev_lt : ∀ᶠ q : ℕ in atTop,
      (q : ℝ) ^ d * ((n : ℝ) * Real.exp (-(q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ)))) < 1 :=
    (tendsto_pow_mul_exp_neg_sixth_zero (NeZero.pos n) d).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev_log, hev_lt, eventually_ge_atTop (max 64 n)] with q hq_log hq_lt hq_ge
  have hq64 : 64 ≤ q := le_trans (le_max_left _ _) hq_ge
  have hqn : n ≤ q := le_trans (le_max_right _ _) hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let m : ℕ := ⌈selfRandRewriteTarget n (q : ℝ)⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (selfRandRewriteTarget_pos_of_two_le hn_pos (by omega))
  have hm_le : m ≤ n * q := ceil_selfRandRewriteTarget_le_mul n q
  let s : ℕ := ⌈2 * Real.log (q : ℝ) / (-Real.log ρ')⌉₊ + 1
  let T₀ : ℕ := K * s
  let B : ℝ := 1 + 2 * (T₀ : ℝ)
  have hs_cast : (s : ℝ) = (⌈2 * Real.log (q : ℝ) / (-Real.log ρ')⌉₊ : ℝ) + 1 := by
    push_cast [s]; rfl
  have hs_ge : 2 * Real.log (q : ℝ) / (-Real.log ρ') ≤ (s : ℝ) := by
    linarith [Nat.le_ceil (2 * Real.log (q : ℝ) / (-Real.log ρ'))]
  have hs_lt : (s : ℝ) < 2 * Real.log (q : ℝ) / (-Real.log ρ') + 2 := by
    have hnn : 0 ≤ 2 * Real.log (q : ℝ) / (-Real.log ρ') := div_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))))
      (le_of_lt hneglog_pos)
    linarith [Nat.ceil_lt_add_one hnn]
  have hB_le_rpow : B ≤ (q : ℝ) ^ (1 / 12 : ℝ) := by
    refine le_trans ?_ hq_log
    dsimp [B, T₀, C1, C2]
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hs_lt) (Nat.cast_nonneg K)
    rw [show 2 * Real.log (q : ℝ) / (-Real.log ρ') = (2 / (-Real.log ρ')) * Real.log (q : ℝ) by
      ring] at h1
    push_cast; linarith
  have hB_pos : 0 < B := by positivity
  have hρ_pow_le : ρ ^ s ≤ 1 / (q : ℝ) ^ 2 := by
    refine (pow_le_pow_left₀ hρ0 hρ_le s).trans ?_
    have hlog_le : (s : ℝ) * Real.log ρ' ≤ -2 * Real.log (q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hs_ge (le_of_lt hneglog_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hneglog_pos)] at this; linarith
    rw [← Real.exp_log (pow_pos hρ'_pos s), Real.log_pow]
    have hq2 : 1 / (q : ℝ) ^ 2 = Real.exp (-2 * Real.log (q : ℝ)) := by
      rw [mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hq_pos, Real.rpow_neg (le_of_lt hq_pos),
        show (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ 2 by norm_cast, one_div]
    exact hq2 ▸ Real.exp_le_exp.mpr hlog_le
  have hm_rem_le : (m : ℝ) * ρ ^ s ≤ 1 := by
    have hprod := mul_le_mul (by exact_mod_cast hm_le : (m : ℝ) ≤ (n : ℝ) * (q : ℝ))
      hρ_pow_le (pow_nonneg hρ0 s) (by positivity)
    have h1 : ((n : ℝ) * (q : ℝ)) * (1 / (q : ℝ) ^ 2) = (n : ℝ) / (q : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos; field_simp [hq0]
    exact hprod.trans (h1 ▸ (div_le_one hq_pos).mpr (by exact_mod_cast hqn))
  have h16 := sixteen_le_rpow_two_thirds hq64
  have h112_le_23 : (q : ℝ) ^ (1 / 12 : ℝ) ≤ (1 / 8 : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ) := by
    have h64_7 : (8 : ℝ) ≤ (64 : ℝ) ^ (7 / 12 : ℝ) := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (6 : ℝ) * (7 / 12 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
      nlinarith [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
        Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h712 := h64_7.trans (Real.rpow_le_rpow (by norm_num)
      (by exact_mod_cast hq64 : (64 : ℝ) ≤ (q : ℝ)) (by norm_num))
    have hprod : (q : ℝ) ^ (1 / 12 : ℝ) * (q : ℝ) ^ (7 / 12 : ℝ) = (q : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; norm_num
    linarith [mul_le_mul_of_nonneg_left h712 (Real.rpow_nonneg (le_of_lt hq_pos) (1 / 12 : ℝ))]
  have h2T_le : 2 * (T₀ : ℝ) ≤ (1 / 8 : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ) :=
    (show 2 * (T₀ : ℝ) ≤ B by dsimp [B]; linarith).trans (hB_le_rpow.trans h112_le_23)
  let θ : ℝ := (q : ℝ) ^ (2 / 3 : ℝ) / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  let π := Measure.pi fun _ : Fin m ↦ ν
  let good : Set (Fin m → ZMod n) := {ω | IsWithinCapacity q
    (stateTrajectory selfRandEncodeSkip (zeroCellState n) (extendInputs ω) m)}
  let bad : Fin n → Set (Fin m → ZMod n) := fun j ↦ {ω | θ ≤ skipMartingale p j T₀ m ω}
  have hcompl_sub : goodᶜ ⊆ ⋃ j : Fin n, bad j := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good, isWithinCapacity_iff, not_forall,
      not_lt] at hω
    rcases hω with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq, bad]
    have hload_ge : (q : ℝ) ≤ skipLoad j m ω := by
      rw [← stateTrajectory_selfRandEncodeSkip_eq_skipLoad]; exact_mod_cast hj
    have hdecomp := skipLoad_sub_mean_eq hp_sum j T₀ m ω
    have hT_div : T₀ / K = s := Nat.mul_div_right s (by dsimp [K]; omega)
    have hrem := abs_skipPoissonRem_le p j T₀
      (fun z ↦ by have hz := hosc j T₀ z; rwa [hT_div] at hz) m ω
    have hmμ_le : (m : ℝ) * skipStationaryMean n p ≤ (q : ℝ) - (q : ℝ) ^ (2 / 3 : ℝ) + 1 :=
      ((mul_le_mul_of_nonneg_left (skipStationaryMean_mem_Icc_inv hp hp_sum).2
        (Nat.cast_nonneg m)).trans_eq (mul_one_div _ _)).trans
        (div_ceil_selfRandRewriteTarget_le hn_pos (by omega : 2 ≤ q))
    have hpot_diff : skipPotential p j T₀ (0, 0) - skipPotential p j T₀ (skipChain m ω) ≤
        2 * (T₀ : ℝ) := by
      linarith [(le_abs_self _).trans (abs_skipPotential_le hp hp_sum j T₀ (0, 0)),
        (neg_le_abs _).trans (abs_skipPotential_le hp hp_sum j T₀ (skipChain m ω))]
    dsimp [θ]
    linarith [(le_abs_self _).trans hrem, hm_rem_le, h2T_le, h16]
  have hexp_tail (j : Fin n) :
      π.real (bad j) ≤ Real.exp (-(q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ))) := by
    refine (martingale_tail_le ν j T₀ m hm_pos hθ_pos).trans (Real.exp_le_exp.mpr ?_)
    have hBsq : ((q : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (q : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]; norm_num
    have hq_split : (q : ℝ) ^ (1 / 6 : ℝ) * (q : ℝ) = (q : ℝ) ^ (7 / 6 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (q : ℝ)]; rw [← Real.rpow_add hq_pos]; norm_num
    have hden_le : 2 * B ^ 2 * (m : ℝ) ≤ 2 * (n : ℝ) * (q : ℝ) ^ (7 / 6 : ℝ) := by
      calc 2 * B ^ 2 * (m : ℝ)
          ≤ 2 * (q : ℝ) ^ (1 / 6 : ℝ) * ((n : ℝ) * (q : ℝ)) := mul_le_mul
            (mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (le_of_lt hB_pos) hB_le_rpow 2).trans_eq hBsq) (by norm_num))
            (by exact_mod_cast hm_le) (Nat.cast_nonneg m) (by positivity)
        _ = 2 * (n : ℝ) * (q : ℝ) ^ (7 / 6 : ℝ) := by rw [← hq_split]; ring
    have hsimp : θ ^ 2 / (2 * (n : ℝ) * (q : ℝ) ^ (7 / 6 : ℝ)) =
        (q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ)) := by
      dsimp [θ]
      have hpow : ((q : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (q : ℝ) ^ (1 / 6 : ℝ) * (q : ℝ) ^ (7 / 6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos), ← Real.rpow_add hq_pos]
        norm_num
      rw [div_pow, hpow]
      have hq76 : (q : ℝ) ^ (7 / 6 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq_pos _)
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_real; field_simp [hn0, hq76]; ring
    rw [show -θ ^ 2 / (2 * (1 + 2 * (T₀ : ℝ)) ^ 2 * (m : ℝ)) =
        -(θ ^ 2 / (2 * B ^ 2 * (m : ℝ))) by dsimp [B]; rw [neg_div], neg_div, ← hsimp]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg θ) (by positivity) hden_le)
  have hbad_le : π.real goodᶜ ≤ (n : ℝ) * Real.exp (-(q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ))) :=
    (measureReal_mono hcompl_sub).trans ((measureReal_iUnion_fintype_le bad).trans
      ((Finset.sum_le_sum fun j _ ↦ hexp_tail j).trans_eq (by simp)))
  have hfail_le : (n : ℝ) * Real.exp (-(q : ℝ) ^ (1 / 6 : ℝ) / (8 * (n : ℝ))) ≤
      1 / (q : ℝ) ^ d := by
    rw [le_div_iff₀ (pow_pos hq_pos d), mul_comm]; exact le_of_lt hq_lt
  have hcompl_eq : π.real goodᶜ = 1 - π.real good := by
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  change 1 - 1 / (q : ℝ) ^ d ≤ π.real good; linarith

/-! ### Theorem 1 for the Skip-on-Repeat Encoder `selfRandEncodeSkip` -/

/-- **Theorem 1 (super-polynomial $1 - 1/q^d$ capacity guarantee for `selfRandEncodeSkip`).**
For any $n = l^k > 0$, any i.i.d. probability measure $\nu$ on $\mathbb{Z}_{l^k}$, and any
polynomial degree $d \in \mathbb{N}$, for all sufficiently large $q \in \mathbb{N}$ the literal
Step-1 skip-on-repeat self-randomized encoder `selfRandEncodeSkip` performs at least
$\lceil l^k (q - q^{2/3}) \rceil$ rewrites within $q$-level capacity (`IsWithinCapacity q`) with
probability at least $1 - 1 / q^d$. -/
theorem theorem_selfRandSkip_eventually_poly_highProb {l k : ℕ} [NeZero (l ^ k)]
    (ν : Measure (ZMod (l ^ k))) [IsProbabilityMeasure ν] (d : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      1 - 1 / (q : ℝ) ^ d ≤
        (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ ↦ ν).real
          {ω | IsWithinCapacity q
            (stateTrajectory selfRandEncodeSkip (zeroCellState (l ^ k)) (extendInputs ω)
              ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊)} := by
  by_cases h1 : (supportZMod ν).card ≤ 1
  · filter_upwards [eventually_ge_atTop 2] with q hq
    rw [selfRandSkip_withinCapacity_of_card_le_one ν h1 hq]
    have : 0 ≤ 1 / (q : ℝ) ^ d := by positivity
    linarith
  · by_cases h2 : (supportZMod ν).card = 2
    · filter_upwards [eventually_ge_atTop 64] with q hq
      rw [selfRandSkip_withinCapacity_of_card_eq_two ν h2 hq]
      have : 0 ≤ 1 / (q : ℝ) ^ d := by positivity
      linarith
    · exact selfRandSkip_eventually_poly_of_three_le_card ν (by omega) d

/-- **Theorem 1 (asymptotic probability-$1$ capacity guarantee for `selfRandEncodeSkip`).**
For any $n = l^k > 0$ and any i.i.d. probability measure $\nu$ on $\mathbb{Z}_{l^k}$, the
probability that `selfRandEncodeSkip` remains within $q$-level capacity after
$\lceil l^k (q - q^{2/3}) \rceil$ rewrites converges to $1$ as $q \to \infty$. -/
theorem theorem_selfRandSkip_withinCapacity_tendsto_one {l k : ℕ} [NeZero (l ^ k)]
    (ν : Measure (ZMod (l ^ k))) [IsProbabilityMeasure ν] :
    Tendsto (fun q : ℕ ↦
      (Measure.pi fun _ : Fin ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊ ↦ ν).real
        {ω | IsWithinCapacity q
          (stateTrajectory selfRandEncodeSkip (zeroCellState (l ^ k)) (extendInputs ω)
            ⌈selfRandRewriteTarget (l ^ k) (q : ℝ)⌉₊)}) atTop (nhds 1) := by
  have hlow_lim : Tendsto (fun q : ℕ ↦ (1 : ℝ) - 1 / (q : ℝ) ^ 1) atTop (nhds (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa only [pow_one] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [sub_zero] at hlow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (theorem_selfRandSkip_eventually_poly_highProb ν 1) ?_
  filter_upwards with q
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end Papers.arxiv_0910_2005
