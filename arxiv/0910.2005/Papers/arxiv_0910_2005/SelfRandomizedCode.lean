module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_0910_2005.SystemModel

/-!
# Section III: Self-Randomized Modulation Codes — Encoder, Decoder, and Coupling

Formalizes the encoding/decoding algorithm, trajectory invariants, periodic shift randomization,
exact input-to-write-trace bijection and uniform product-measure pushforward, and the stationary
analysis of the skip-on-repeat encoder (`selfRandEncodeSkip`) from Section III (*Self-randomized
Modulation Codes*, Remark 1, and Theorem 1) of Fan Zhang and Henry D. Pfister, *Modulation Codes
for Flash Memory Based on Load-Balancing Theory* (`arXiv:0910.2005v1`).

## Main definitions and results

* `weightedCellSum`, `weightedCellSum_eq_sum_Ico`, `triangularNum`, `selfRandDecode`,
  `selfRandDelta`, `selfRandShift`, `selfRandWriteCell`, `selfRandEncode`, `selfRandEncodeSkip`.
* `sum_shift_pmf_eq_one`, `cycleAvgWriteProb_eq_inv`, `diffPMF`, `sum_diffPMF_eq_one`,
  `sum_cycle_shift_pmf_eq_one`.
* `extendInputs`, `selfRandWriteTrace`, `stateTrajectory_selfRand_eq_card_fiber`,
  `uniformZModMeasure`, `uniformZModMeasure_eq_toMeasure_uniformFintype`,
  `measurePreserving_selfRandWriteTrace`.
* `stutterCount`, `stutterCompress`, `stateTrajectory_selfRandEncodeSkip_eq_compress`,
  `skipStationaryWeight`, `skipTransitionKernel`, `selfRandEncodeSkip_stationary`,
  `selfRandEncodeSkip_stationary_writeProb`.
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Section III: Self-Randomized Decoder and Encoder -/

/-- Weighted cell-level sum $s_t = \sum_{i=0}^{n-1} i \cdot s_t(i)$ used by Step 2 of the
self-randomized decoding algorithm (matching $\sum_{i=1}^{n-1} i\, s_t(i)$ in the paper). -/
def weightedCellSum {n : ℕ} (s : CellState n) : ℕ := ∑ i : Fin n, (i : ℕ) * s i

@[simp] theorem weightedCellSum_zero (n : ℕ) : weightedCellSum (zeroCellState n) = 0 := by
  simp [weightedCellSum]

/-- Equivalence of `weightedCellSum` with the restricted sum over $1 \le i < n$, matching
$\sum_{i=1}^{n-1} i\, s_t(i)$ in Step 2 of the decoding algorithm. -/
theorem weightedCellSum_eq_sum_Ico {n : ℕ} (s : CellState n) :
    weightedCellSum s = ∑ i : Fin n, if 1 ≤ (i : ℕ) then (i : ℕ) * s i else 0 := by
  unfold weightedCellSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · have hi0 : (i : ℕ) = 0 := by omega
    simp [hi0]

theorem weightedCellSum_eq_sum_filter {n : ℕ} (s : CellState n) :
    weightedCellSum s =
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ 1 ≤ (i : ℕ)), (i : ℕ) * s i := by
  rw [Finset.sum_filter]
  exact weightedCellSum_eq_sum_Ico s

theorem weightedCellSum_eq_sum_Ico_attach {n : ℕ} (s : CellState n) :
    weightedCellSum s =
      ∑ i ∈ (Finset.Ico 1 n).attach, i.1 * s ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩ := by
  rw [weightedCellSum_eq_sum_filter]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, (Finset.mem_Ico.mp j.2).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp j.2).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Triangular number $\frac{r(r+1)}{2} = \sum_{t=1}^r t$, representing the accumulated
deterministic randomizing shift subtracted by the decoder in Step 2. -/
def triangularNum (r : ℕ) : ℕ := r * (r + 1) / 2

@[simp] theorem triangularNum_zero : triangularNum 0 = 0 := rfl

theorem triangularNum_succ (r : ℕ) : triangularNum (r + 1) = triangularNum r + (r + 1) := by
  unfold triangularNum
  have hmul : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Step 2 of the self-randomized decoding algorithm:
$\hat{x}_t = g(\bar{s}_t) = \bigl(\sum_{i=1}^{n-1} i\, s_t(i) - \frac{r_t(r_t+1)}{2}\bigr) \bmod n$
in $\mathbb{Z}_n$ (where $n = l^k$ and $r_t = \|\bar{s}_t\|_1$). -/
def selfRandDecode {n : ℕ} (s : CellState n) : ZMod n :=
  (weightedCellSum s : ZMod n) - (triangularNum (cellL1Norm s) : ZMod n)

@[simp] theorem selfRandDecode_zero (n : ℕ) : selfRandDecode (zeroCellState n) = 0 := by
  simp [selfRandDecode]

/-- Step 2 input-symbol difference $\Delta x_t = (x_t - \hat{x}_{t-1}) \bmod n \in \mathbb{Z}_n$. -/
def selfRandDelta {n : ℕ} (s : CellState n) (x : ZMod n) : ZMod n := x - selfRandDecode s

/-- The deterministic randomizing shift $a_{t,k,l} = (r_{t-1} + 1) \bmod n \in \mathbb{Z}_n$
added at Step 2 of the encoding algorithm. -/
def selfRandShift (n : ℕ) (r : ℕ) : ZMod n := ((r + 1 : ℕ) : ZMod n)

/-- Step 2 target cell index $w_t = (\Delta x_t + r_{t-1} + 1) \bmod n \in \mathrm{Fin}\,n$. -/
def selfRandWriteCell {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) : Fin n :=
  ⟨(selfRandDelta s x + selfRandShift n (cellL1Norm s)).val, ZMod.val_lt _⟩

@[simp] theorem coe_selfRandWriteCell {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    ((selfRandWriteCell s x : ℕ) : ZMod n) =
      selfRandDelta s x + selfRandShift n (cellL1Norm s) :=
  ZMod.natCast_zmod_val _

/-- The self-randomized encoder $\bar{s}_t = f(\bar{s}_{t-1}, x_t)$ that increments cell $w_t$
by $1$ at every rewrite (matching Footnote 1 and the proof of Theorem 1, where $r_t = t$). -/
def selfRandEncode {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) : CellState n :=
  incrCell s (selfRandWriteCell s x)

/-- The skip-on-repeat variant of the self-randomized encoder (Step 1: "If $\hat{x}_{t-1} = x_t$,
then do nothing"; otherwise increment cell $w_t$ by $1$). -/
def selfRandEncodeSkip {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) : CellState n :=
  if selfRandDecode s = x then s else selfRandEncode s x

/-! ### Exact Decodability, Monotonicity, and Single-Cell Increment Properties -/

/-- Incrementing cell $w$ by $1$ increases the weighted cell sum $\sum_i i\, s(i)$ by $w$. -/
@[simp] theorem weightedCellSum_incrCell {n : ℕ} (s : CellState n) (w : Fin n) :
    weightedCellSum (incrCell s w) = weightedCellSum s + (w : ℕ) := by
  unfold weightedCellSum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (i : ℕ) * s i)
    (Finset.mem_univ w)]
  simp only [incrCell_self]
  have hsum : ∑ x ∈ Finset.univ.erase w, (x : ℕ) * incrCell s w x =
      ∑ x ∈ Finset.univ.erase w, (x : ℕ) * s x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [incrCell_ne s (Finset.ne_of_mem_erase hx)]
  rw [hsum]; ring

/-- Effect of incrementing cell $w$ on the self-randomized decoder output:
$g(\mathrm{incrCell}(\bar{s}, w)) = g(\bar{s}) + w - (r + 1) \pmod n$. -/
theorem selfRandDecode_incrCell {n : ℕ} (s : CellState n) (w : Fin n) :
    selfRandDecode (incrCell s w) =
      selfRandDecode s + ((w : ℕ) : ZMod n) - ((cellL1Norm s + 1 : ℕ) : ZMod n) := by
  unfold selfRandDecode
  rw [weightedCellSum_incrCell, cellL1Norm_incrCell, triangularNum_succ]
  push_cast; ring

/-- Exact decodability of `selfRandEncode`: decoding after encoding recovers $x$. -/
@[simp] theorem selfRandDecode_selfRandEncode {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    selfRandDecode (selfRandEncode s x) = x := by
  unfold selfRandEncode
  rw [selfRandDecode_incrCell, coe_selfRandWriteCell]
  unfold selfRandDelta selfRandShift; ring

/-- Exact decodability of `selfRandEncodeSkip`: decoding after encoding recovers $x$. -/
@[simp] theorem selfRandDecode_selfRandEncodeSkip {n : ℕ} [NeZero n]
    (s : CellState n) (x : ZMod n) : selfRandDecode (selfRandEncodeSkip s x) = x := by
  unfold selfRandEncodeSkip
  split_ifs with h
  · exact h
  · exact selfRandDecode_selfRandEncode s x

/-- `selfRandEncode` never decreases any cell charge level. -/
theorem le_selfRandEncode {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    s ≤ selfRandEncode s x :=
  le_incrCell s (selfRandWriteCell s x)

/-- `selfRandEncodeSkip` never decreases any cell charge level. -/
theorem le_selfRandEncodeSkip {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    s ≤ selfRandEncodeSkip s x := by
  unfold selfRandEncodeSkip; split_ifs
  · exact le_rfl
  · exact le_selfRandEncode s x

/-- `(selfRandEncode, selfRandDecode)` is a valid modulation code in $\mathcal{Q}$. -/
theorem isValidModulationCode_selfRand {n : ℕ} [NeZero n] :
    IsValidModulationCode (selfRandEncode (n := n)) selfRandDecode where
  decode_encode := selfRandDecode_selfRandEncode
  monotone_state := le_selfRandEncode

/-- `(selfRandEncodeSkip, selfRandDecode)` is a valid modulation code in $\mathcal{Q}$. -/
theorem isValidModulationCode_selfRandSkip {n : ℕ} [NeZero n] :
    IsValidModulationCode (selfRandEncodeSkip (n := n)) selfRandDecode where
  decode_encode := selfRandDecode_selfRandEncodeSkip
  monotone_state := le_selfRandEncodeSkip

theorem mem_validModulationCodes_selfRand {n : ℕ} [NeZero n] :
    (selfRandEncode (n := n), selfRandDecode (n := n)) ∈ validModulationCodes n (ZMod n) :=
  isValidModulationCode_selfRand

theorem mem_validModulationCodes_selfRandSkip {n : ℕ} [NeZero n] :
    (selfRandEncodeSkip (n := n), selfRandDecode (n := n)) ∈ validModulationCodes n (ZMod n) :=
  isValidModulationCode_selfRandSkip

/-- `selfRandEncode` uses single-cell unit increments at every state $s$. -/
theorem isSingleCellIncrementAt_selfRand {n : ℕ} [NeZero n] (s : CellState n) :
    IsSingleCellIncrementAt (selfRandEncode (n := n)) s :=
  fun x ↦ Or.inr ⟨selfRandWriteCell s x, rfl⟩

/-- `selfRandEncodeSkip` uses single-cell unit increments at every state $s$. -/
theorem isSingleCellIncrementAt_selfRandSkip {n : ℕ} [NeZero n] (s : CellState n) :
    IsSingleCellIncrementAt (selfRandEncodeSkip (n := n)) s := by
  intro x; unfold selfRandEncodeSkip; split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨selfRandWriteCell s x, rfl⟩

/-- Each step of `selfRandEncode` increases the $\ell_1$ norm $r_t = \|\bar{s}_t\|_1$ by $1$. -/
@[simp] theorem cellL1Norm_selfRandEncode {n : ℕ} [NeZero n] (s : CellState n) (x : ZMod n) :
    cellL1Norm (selfRandEncode s x) = cellL1Norm s + 1 :=
  cellL1Norm_incrCell s (selfRandWriteCell s x)

/-! ### Multi-Step Trajectory Invariants and Closed-Form Write Index -/

/-- Along a trajectory of `selfRandEncode` starting from $\bar{s}_0 = (0, \dots, 0)$, the $\ell_1$
norm after $t$ rewrites is deterministically $r_t = t$ (Theorem 1 proof, line 401). -/
@[simp] theorem cellL1Norm_stateTrajectory_selfRand {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) :
    cellL1Norm (stateTrajectory selfRandEncode (zeroCellState n) x t) = t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- After step $t + 1$ (0-indexed input `x t`), decoding the trajectory of `selfRandEncode`
recovers `x t`. -/
theorem selfRandDecode_stateTrajectory_selfRand_succ {n : ℕ} [NeZero n]
    (x : ℕ → ZMod n) (t : ℕ) :
    selfRandDecode (stateTrajectory selfRandEncode (zeroCellState n) x (t + 1)) = x t :=
  isValidModulationCode_selfRand.decode_stateTrajectory_succ (zeroCellState n) x t

/-- After step $t + 1$ (0-indexed input `x t`), decoding the trajectory of `selfRandEncodeSkip`
recovers `x t`. -/
theorem selfRandDecode_stateTrajectory_selfRandSkip_succ {n : ℕ} [NeZero n]
    (x : ℕ → ZMod n) (t : ℕ) :
    selfRandDecode (stateTrajectory selfRandEncodeSkip (zeroCellState n) x (t + 1)) = x t :=
  isValidModulationCode_selfRandSkip.decode_stateTrajectory_succ (zeroCellState n) x t

/-- The previously decoded input symbol $\hat{x}_{t-1}$ before rewrite step $t$ (0-indexed),
initialized to $x_0 = 0$ at $t = 0$ and equal to `x (t - 1)` for $t \ge 1$. -/
def prevInput {n : ℕ} (x : ℕ → ZMod n) : ℕ → ZMod n
  | 0 => 0
  | t + 1 => x t

@[simp] theorem prevInput_zero {n : ℕ} (x : ℕ → ZMod n) : prevInput x 0 = 0 := rfl
@[simp] theorem prevInput_succ {n : ℕ} (x : ℕ → ZMod n) (t : ℕ) : prevInput x (t + 1) = x t := rfl

/-- At every step $t \ge 0$, the decoder output on the trajectory of `selfRandEncode` starting
from `zeroCellState n` equals `prevInput x t`. -/
theorem selfRandDecode_stateTrajectory_selfRand {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) :
    selfRandDecode (stateTrajectory selfRandEncode (zeroCellState n) x t) = prevInput x t := by
  cases t <;> simp

/-- Closed-form cell index written at 0-indexed step $t$ (the $(t+1)$-th rewrite) along a
trajectory of `selfRandEncode` starting from `zeroCellState n`:
$w_t = (x_t - x_{t-1} + t + 1) \bmod n$. -/
def closedFormWriteCell {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) : Fin n :=
  ⟨(x t - prevInput x t + ((t + 1 : ℕ) : ZMod n)).val, ZMod.val_lt _⟩

@[simp] theorem val_closedFormWriteCell {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) :
    (closedFormWriteCell x t).val = (x t - prevInput x t + ((t + 1 : ℕ) : ZMod n)).val := rfl

/-- Along any trajectory of `selfRandEncode` from `zeroCellState n`, the write index chosen at
step $t$ equals `closedFormWriteCell x t`. -/
theorem selfRandWriteCell_stateTrajectory_selfRand {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) :
    selfRandWriteCell (stateTrajectory selfRandEncode (zeroCellState n) x t) (x t) =
      closedFormWriteCell x t := by
  apply Fin.ext; dsimp [selfRandWriteCell, closedFormWriteCell, selfRandDelta, selfRandShift]
  rw [selfRandDecode_stateTrajectory_selfRand, cellL1Norm_stateTrajectory_selfRand]

/-- Explicit closed-form recurrence for the state trajectory of `selfRandEncode`. -/
theorem stateTrajectory_selfRand_succ_eq {n : ℕ} [NeZero n] (x : ℕ → ZMod n) (t : ℕ) :
    stateTrajectory selfRandEncode (zeroCellState n) x (t + 1) =
      incrCell (stateTrajectory selfRandEncode (zeroCellState n) x t)
        (closedFormWriteCell x t) := by
  rw [stateTrajectory_succ, selfRandEncode, selfRandWriteCell_stateTrajectory_selfRand]

/-- Exact indicator-sum formula for the charge level of cell $j$ after $m$ rewrites under
`selfRandEncode`: $\bar{s}_m(j) = \sum_{t=0}^{m-1} \mathbf{1}_{\{w_t = j\}}$. -/
theorem stateTrajectory_selfRand_apply {n : ℕ} [NeZero n]
    (x : ℕ → ZMod n) (m : ℕ) (j : Fin n) :
    stateTrajectory selfRandEncode (zeroCellState n) x m j =
      ∑ t ∈ Finset.range m, if closedFormWriteCell x t = j then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stateTrajectory_selfRand_succ_eq, Finset.sum_range_succ, ← ih]
    by_cases h : closedFormWriteCell x m = j
    · subst h; simp [incrCell_self]
    · simp [incrCell_ne _ (Ne.symm h), h]

/-! ### Remark 1 & Theorem 1: Periodic Randomization and Cycle Uniformity -/

/-- When the randomizing shift $a_{t,k,l} = i$ ranges over all elements of $\mathbb{Z}_n$, the
write probabilities $p(j - i)$ for any target cell $j \in \mathbb{Z}_n$ sum to $\sum_x p(x) = 1$
(Theorem 1 proof, lines 413–415). -/
theorem sum_shift_pmf_eq_one {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∑ x : ZMod n, p x = 1) (j : ZMod n) : ∑ i : ZMod n, p (j - i) = 1 := by
  simpa [hp] using Equiv.sum_comp (Equiv.subLeft j) p

/-- Over a full period of $n$ shifts $i \in \mathbb{Z}_n$, the cycle-averaged probability of
writing to cell $j$ is $\frac{1}{n} \sum_{i \in \mathbb{Z}_n} p(j - i) = \frac{1}{n}$,
which is uniform over $j \in \mathbb{Z}_n$ and independent of the input distribution $p$. -/
theorem cycleAvgWriteProb_eq_inv {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∑ x : ZMod n, p x = 1) (j : ZMod n) :
    (1 / (n : ℝ)) * (∑ i : ZMod n, p (j - i)) = 1 / (n : ℝ) := by
  rw [sum_shift_pmf_eq_one hp j, mul_one]

/-- The probability mass function
$\tilde{p}(\delta) = \sum_{u \in \mathbb{Z}_n} p(u)\, p(u + \delta)$ of the difference
$\Delta x_t = x_t - x_{t-1} \in \mathbb{Z}_n$ of two i.i.d. inputs $x_t, x_{t-1} \sim p$. -/
def diffPMF {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (δ : ZMod n) : ℝ :=
  ∑ u : ZMod n, p u * p (u + δ)

theorem diffPMF_def {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (δ : ZMod n) :
    diffPMF p δ = ∑ u : ZMod n, p u * p (u + δ) := rfl

/-- If $p$ is nonnegative on $\mathbb{Z}_n$, then `diffPMF p` is nonnegative on $\mathbb{Z}_n$. -/
theorem diffPMF_nonneg {n : ℕ} [NeZero n] {p : ZMod n → ℝ} (hp : ∀ x, 0 ≤ p x) (δ : ZMod n) :
    0 ≤ diffPMF p δ :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (hp u) (hp (u + δ))

/-- If $\sum_{x \in \mathbb{Z}_n} p(x) = 1$, then `diffPMF p` is a valid normalized PMF on
$\mathbb{Z}_n$: $\sum_{\delta \in \mathbb{Z}_n} \mathrm{diffPMF}\,p\,\delta = 1$. -/
theorem sum_diffPMF_eq_one {n : ℕ} [NeZero n] {p : ZMod n → ℝ} (hp : ∑ x : ZMod n, p x = 1) :
    ∑ δ : ZMod n, diffPMF p δ = 1 := by
  unfold diffPMF; rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod n, (∑ δ : ZMod n, p u * p (u + δ)) = p u := fun u ↦ by
    have h := Equiv.sum_comp (Equiv.addLeft u) p
    rw [← Finset.mul_sum]; simpa [hp] using congrArg (p u * ·) h
  simp_rw [hinner, hp]

/-- For two i.i.d. inputs $x_t, x_{t-1} \sim p$, the write-index probabilities
$\Pr(w_t = j) = \mathrm{diffPMF}\,p\,(j - i)$ sum to $1$ over every full period of shifts
$i \in \mathbb{Z}_n$, with cycle-averaged write probability $1/n$ for every cell $j$. -/
theorem sum_shift_diffPMF_eq_one {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∑ x : ZMod n, p x = 1) (j : ZMod n) : ∑ i : ZMod n, diffPMF p (j - i) = 1 :=
  sum_shift_pmf_eq_one (sum_diffPMF_eq_one hp) j

/-- Canonical equivalence between `Fin n` and `ZMod n` via natural-number coercion and
`ZMod.val`. -/
def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun k := (k.val : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv k := by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  right_inv z := ZMod.natCast_zmod_val z

/-- Bijection between `Fin n` and `ZMod n` mapping step offset `k : Fin n` in a cycle starting
at time $t_0$ to the shift $a_{t_0 + k, k, l} = (t_0 + k + 1) \bmod n \in \mathbb{Z}_n$. -/
def cycleShiftEquiv {n : ℕ} [NeZero n] (t₀ : ℕ) : Fin n ≃ ZMod n :=
  (finZModEquiv n).trans (Equiv.addLeft ((t₀ + 1 : ℕ) : ZMod n))

@[simp] theorem cycleShiftEquiv_apply {n : ℕ} [NeZero n] (t₀ : ℕ) (k : Fin n) :
    cycleShiftEquiv t₀ k = ((t₀ + k.val + 1 : ℕ) : ZMod n) := by
  change ((t₀ + 1 : ℕ) : ZMod n) + (k.val : ZMod n) = ((t₀ + k.val + 1 : ℕ) : ZMod n)
  push_cast; ring

/-- Over any $n$ consecutive rewrites $t = t_0, t_0 + 1, \dots, t_0 + n - 1$, the deterministic
shifts $a_{t,k,l} = (t + 1) \bmod n$ visit every residue in $\mathbb{Z}_n$ exactly once, so the
sum of write probabilities $\sum_{k=0}^{n-1} p(j - a_{t_0 + k, k, l})$ equals $1$ for every cell
$j \in \mathbb{Z}_n$. -/
theorem sum_cycle_shift_pmf_eq_one {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∑ x : ZMod n, p x = 1) (t₀ : ℕ) (j : ZMod n) :
    (∑ k : Fin n, p (j - ((t₀ + k.val + 1 : ℕ) : ZMod n))) = 1 := by
  have hcomp : (∑ k : Fin n, p (j - ((t₀ + k.val + 1 : ℕ) : ZMod n))) =
      ∑ k : Fin n, p (j - cycleShiftEquiv t₀ k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [cycleShiftEquiv_apply]
  rw [hcomp, Equiv.sum_comp (cycleShiftEquiv t₀) (fun i ↦ p (j - i)), sum_shift_pmf_eq_one hp j]

/-! ### Input-to-Write-Trace Bijection and Uniform Product Measure -/

/-- Extension of an $m$-step input tuple $\omega : \mathrm{Fin}\,m \to \mathrm{ZMod}\,n$ to an
infinite sequence $\mathbb{N} \to \mathrm{ZMod}\,n$ padded with zeros after step $m$. -/
def extendInputs {n m : ℕ} (ω : Fin m → ZMod n) (t : ℕ) : ZMod n :=
  if h : t < m then ω ⟨t, h⟩ else 0

@[simp] theorem extendInputs_of_lt {n m : ℕ} (ω : Fin m → ZMod n) {t : ℕ} (ht : t < m) :
    extendInputs ω t = ω ⟨t, ht⟩ := by simp [extendInputs, ht]

@[simp] theorem extendInputs_of_le {n m : ℕ} (ω : Fin m → ZMod n) {t : ℕ} (ht : m ≤ t) :
    extendInputs ω t = 0 := by simp [extendInputs, Nat.not_lt.mpr ht]

private def recoverInputsNat {n : ℕ} [NeZero n] (y : ℕ → ZMod n) : ℕ → ZMod n
  | 0 => y 0 - 1
  | t + 1 => recoverInputsNat y t + y (t + 1) - ((t + 2 : ℕ) : ZMod n)

private theorem recoverInputsNat_zero {n : ℕ} [NeZero n] (y : ℕ → ZMod n) :
    recoverInputsNat y 0 = y 0 - 1 := rfl

private theorem recoverInputsNat_succ {n : ℕ} [NeZero n] (y : ℕ → ZMod n) (t : ℕ) :
    recoverInputsNat y (t + 1) =
      recoverInputsNat y t + y (t + 1) - ((t + 2 : ℕ) : ZMod n) := rfl

private def recoverInputs {n m : ℕ} [NeZero n] (y : Fin m → Fin n) (t : Fin m) : ZMod n :=
  recoverInputsNat (fun k ↦ if hk : k < m then ((y ⟨k, hk⟩ : ℕ) : ZMod n) else 0) t.val

private theorem recoverInputs_selfRand {n m : ℕ} [NeZero n]
    (ω : Fin m → ZMod n) (k : ℕ) (hk : k < m) :
    recoverInputs (fun t : Fin m ↦ closedFormWriteCell (extendInputs ω) t.val) ⟨k, hk⟩ =
      ω ⟨k, hk⟩ := by
  unfold recoverInputs
  induction k with
  | zero =>
    simp only [recoverInputsNat_zero, hk, ↓reduceDIte]
    dsimp [closedFormWriteCell, prevInput, extendInputs]
    simp only [hk, ↓reduceDIte, ZMod.natCast_zmod_val]
    ring
  | succ k ih =>
    have hk0 : k < m := Nat.lt_of_succ_lt hk
    have ih' := ih hk0
    rw [recoverInputsNat_succ, ih']
    simp only [hk, ↓reduceDIte]
    dsimp [closedFormWriteCell, prevInput, extendInputs]
    simp only [hk0, hk, ↓reduceDIte, ZMod.natCast_zmod_val]
    push_cast; ring

private theorem closedFormWriteCell_recoverInputs {n m : ℕ} [NeZero n]
    (y : Fin m → Fin n) (k : ℕ) (hk : k < m) :
    closedFormWriteCell (extendInputs (recoverInputs y)) k = y ⟨k, hk⟩ := by
  apply Fin.ext
  dsimp [closedFormWriteCell]
  cases k with
  | zero =>
    simp only [prevInput_zero, sub_zero, extendInputs, hk, ↓reduceDIte, recoverInputs,
      recoverInputsNat_zero]
    have hadd : ((y ⟨0, hk⟩ : ℕ) : ZMod n) - 1 + ((0 + 1 : ℕ) : ZMod n) =
        ((y ⟨0, hk⟩ : ℕ) : ZMod n) := by push_cast; ring
    rw [hadd, ZMod.val_natCast, Nat.mod_eq_of_lt (y ⟨0, hk⟩).isLt]
  | succ k =>
    have hk0 : k < m := Nat.lt_of_succ_lt hk
    simp only [prevInput_succ, extendInputs, hk, hk0, ↓reduceDIte, recoverInputs,
      recoverInputsNat_succ]
    have hadd : (recoverInputsNat (fun j ↦ if hj : j < m then ((y ⟨j, hj⟩ : ℕ) : ZMod n) else 0)
        k + ((y ⟨k + 1, hk⟩ : ℕ) : ZMod n) - ((k + 2 : ℕ) : ZMod n) -
        recoverInputsNat (fun j ↦ if hj : j < m then ((y ⟨j, hj⟩ : ℕ) : ZMod n) else 0) k +
        ((k + 1 + 1 : ℕ) : ZMod n)) = ((y ⟨k + 1, hk⟩ : ℕ) : ZMod n) := by
      push_cast; ring
    rw [hadd, ZMod.val_natCast, Nat.mod_eq_of_lt (y ⟨k + 1, hk⟩).isLt]

/-- Explicit bijection `(Fin m → ZMod n) ≃ (Fin m → Fin n)` mapping an $m$-step input tuple
$\omega : \mathrm{Fin}\,m \to \mathbb{Z}_n$ to the self-randomized write-cell trace
$t \mapsto w_t = (x_t - x_{t-1} + t + 1) \bmod n$. -/
@[no_expose] def selfRandWriteTrace (n m : ℕ) [NeZero n] :
    (Fin m → ZMod n) ≃ (Fin m → Fin n) where
  toFun ω t := closedFormWriteCell (extendInputs ω) t.val
  invFun y := recoverInputs y
  left_inv ω := funext fun ⟨k, hk⟩ ↦ recoverInputs_selfRand ω k hk
  right_inv y := funext fun ⟨k, hk⟩ ↦ closedFormWriteCell_recoverInputs y k hk

@[simp] theorem selfRandWriteTrace_apply {n m : ℕ} [NeZero n]
    (ω : Fin m → ZMod n) (t : Fin m) :
    selfRandWriteTrace n m ω t = closedFormWriteCell (extendInputs ω) t.val := by
  simp [selfRandWriteTrace]

/-- Exact fiber-cardinality formula relating the self-randomized cell load after $m$ rewrites
to the `selfRandWriteTrace` preimage count. -/
theorem stateTrajectory_selfRand_eq_card_fiber {n m : ℕ} [NeZero n]
    (ω : Fin m → ZMod n) (j : Fin n) :
    stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m j =
      (Finset.univ.filter fun t : Fin m ↦ selfRandWriteTrace n m ω t = j).card := by
  rw [stateTrajectory_selfRand_apply, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun t ↦ if closedFormWriteCell (extendInputs ω) t =
      j then 1 else 0)
      m]
  simp_rw [selfRandWriteTrace_apply]

/-- Uniform probability measure on `ZMod n` defined as `(n : ℝ≥0∞)⁻¹ • Measure.count`. -/
noncomputable def uniformZModMeasure (n : ℕ) : Measure (ZMod n) :=
  (n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod n))

theorem uniformZModMeasure_apply (n : ℕ) (s : Set (ZMod n)) :
    uniformZModMeasure n s = (n : ℝ≥0∞)⁻¹ * Measure.count s := rfl

/-- `uniformZModMeasure n` equals the canonical uniform PMF measure
`(PMF.uniformFintype (ZMod n)).toMeasure`. -/
@[simp] theorem uniformZModMeasure_eq_toMeasure_uniformFintype (n : ℕ) [NeZero n] :
    uniformZModMeasure n = (PMF.uniformFintype (ZMod n)).toMeasure := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [uniformZModMeasure_apply, Measure.count_singleton, mul_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.uniformFintype_apply, ZMod.card]

theorem isProbabilityMeasure_uniformZModMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformZModMeasure n) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    simp [uniformZModMeasure, Measure.count_univ, ZMod.card, ENNReal.inv_mul_cancel hn0 hntop]

private theorem isProbabilityMeasure_uniformFinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    simp [Measure.count_univ, ENNReal.inv_mul_cancel hn0 hntop]

/-- Under i.i.d. uniform inputs on `ZMod n`, the write-cell trace `selfRandWriteTrace n m`
pushes the uniform product measure forward to the uniform product measure on `Fin m → Fin n`
(justifying the exact balls-into-bins coupling for uniform inputs). -/
theorem measurePreserving_selfRandWriteTrace (n m : ℕ) [NeZero n] :
    (Measure.pi fun _ : Fin m ↦ uniformZModMeasure n).map (selfRandWriteTrace n m) =
      Measure.pi fun _ : Fin m ↦ (n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n)) := by
  have : IsProbabilityMeasure (uniformZModMeasure n) := isProbabilityMeasure_uniformZModMeasure n
  have : IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) :=
    isProbabilityMeasure_uniformFinMeasure n
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre : (selfRandWriteTrace n m) ⁻¹' {y} = {(selfRandWriteTrace n m).symm y} := by
    ext ω
    simp [Equiv.eq_symm_apply]
  rw [hpre, Measure.pi_singleton, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp [uniformZModMeasure]

/-! ### Skip-on-Repeat Stutter Compression and Stationary Analysis -/

/-- Number of strictly non-repeating write steps executed by `selfRandEncodeSkip` during the
first `t` steps on input sequence `x : ℕ → ZMod n`. -/
def stutterCount {n : ℕ} (x : ℕ → ZMod n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if prevInput x t = x t then stutterCount x t else stutterCount x t + 1

@[simp] theorem stutterCount_zero {n : ℕ} (x : ℕ → ZMod n) : stutterCount x 0 = 0 := rfl

@[simp] theorem stutterCount_succ {n : ℕ} (x : ℕ → ZMod n) (t : ℕ) :
    stutterCount x (t + 1) =
      if prevInput x t = x t then stutterCount x t else stutterCount x t + 1 := rfl

theorem stutterCount_le {n : ℕ} (x : ℕ → ZMod n) (t : ℕ) : stutterCount x t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stutterCount_succ]
    split_ifs <;> omega

private theorem stutterCount_mono {n : ℕ} (x : ℕ → ZMod n) : Monotone (stutterCount x) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [stutterCount_succ]
  split_ifs <;> omega

private theorem prevInput_stateTrajectory_selfRandEncodeSkip {n : ℕ} [NeZero n]
    (x : ℕ → ZMod n) (t : ℕ) :
    selfRandDecode (stateTrajectory selfRandEncodeSkip (zeroCellState n) x t) = prevInput x t := by
  cases t with
  | zero => simp
  | succ t => simp

theorem exists_stutterCompression {n : ℕ} [NeZero n] (x : ℕ → ZMod n) :
    ∃ y : ℕ → ZMod n, ∀ m,
      stateTrajectory selfRandEncodeSkip (zeroCellState n) x m =
        stateTrajectory selfRandEncode (zeroCellState n) y (stutterCount x m) := by
  classical
  have hstep : ∀ t, prevInput x t ≠ x t →
      ∀ s, t < s → stutterCount x t < stutterCount x s := by
    intro t hne s hs
    have hk1 : stutterCount x (t + 1) = stutterCount x t + 1 := by
      rw [stutterCount_succ, ite_eq_right_iff]; exact fun h ↦ absurd h hne
    have hle : stutterCount x (t + 1) ≤ stutterCount x s := stutterCount_mono x hs
    omega
  let y : ℕ → ZMod n := fun r ↦
    if h : ∃ t, stutterCount x t = r ∧ prevInput x t ≠ x t then x h.choose else 0
  have hy_spec : ∀ t, prevInput x t ≠ x t → y (stutterCount x t) = x t := by
    intro t hne
    have hex : ∃ t', stutterCount x t' = stutterCount x t ∧ prevInput x t' ≠ x t' :=
      ⟨t, rfl, hne⟩
    have hc := hex.choose_spec
    have hteq : hex.choose = t := by
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact absurd hc.1 (ne_of_lt (hstep hex.choose hc.2 t hlt))
      · exact absurd hc.1.symm (ne_of_lt (hstep t hne hex.choose hgt))
    simp [y, hex, hteq]
  refine ⟨y, fun m ↦ ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stateTrajectory_succ, ih]
    by_cases hrep : prevInput x m = x m
    · have hk : stutterCount x (m + 1) = stutterCount x m := by
        rw [stutterCount_succ, ite_eq_left_iff]; exact fun h ↦ absurd hrep h
      have hdec : selfRandDecode (stateTrajectory selfRandEncode (zeroCellState n) y
          (stutterCount x m)) = x m := by
        rw [← ih, prevInput_stateTrajectory_selfRandEncodeSkip, hrep]
      rw [hk, selfRandEncodeSkip, ite_eq_left_iff.mpr fun h ↦ absurd hdec h]
    · have hk : stutterCount x (m + 1) = stutterCount x m + 1 := by
        rw [stutterCount_succ, ite_eq_right_iff]; exact fun h ↦ absurd h hrep
      have hdec : selfRandDecode (stateTrajectory selfRandEncode (zeroCellState n) y
          (stutterCount x m)) ≠ x m := by
        rw [← ih, prevInput_stateTrajectory_selfRandEncodeSkip]; exact hrep
      rw [hk, selfRandEncodeSkip, ite_eq_right_iff.mpr fun h ↦ absurd h hdec,
        stateTrajectory_succ, hy_spec m hrep]

/-- Compressed non-repeating input sequence associated to `x : ℕ → ZMod n`, omitting consecutive
repeats $x_t = \hat{x}_{t-1}$ where `selfRandEncodeSkip` performs a no-op. -/
noncomputable def stutterCompress {n : ℕ} [NeZero n] (x : ℕ → ZMod n) : ℕ → ZMod n :=
  (exists_stutterCompression x).choose

/-- Along any input sequence `x : ℕ → ZMod n`, the trajectory of `selfRandEncodeSkip` after $m$
steps equals the trajectory of `selfRandEncode` after `stutterCount x m ≤ m` steps on the
stutter-compressed sequence `stutterCompress x`. -/
theorem stateTrajectory_selfRandEncodeSkip_eq_compress {n : ℕ} [NeZero n]
    (x : ℕ → ZMod n) (m : ℕ) :
    stateTrajectory selfRandEncodeSkip (zeroCellState n) x m =
      stateTrajectory selfRandEncode (zeroCellState n) (stutterCompress x) (stutterCount x m) :=
  (exists_stutterCompression x).choose_spec m

/-- Stationary joint distribution $\pi(x, r) = p(x) / n$ on the decoded-state / counter pair
$(x_t, r_t \bmod n) \in \mathbb{Z}_n \times \mathbb{Z}_n$ for the skip-on-repeat encoder
`selfRandEncodeSkip` under i.i.d. inputs $x_{t+1} \sim p$. -/
noncomputable def skipStationaryWeight {n : ℕ} (p : ZMod n → ℝ) (xr : ZMod n × ZMod n) : ℝ :=
  p xr.1 / (n : ℝ)

/-- One-step transition kernel of $(x_t, r_t \bmod n)$ under `selfRandEncodeSkip` when the next
input symbol $x' \in \mathbb{Z}_n$ is drawn from $p$: if $x' = x$ the state stays $(x, r)$ (no
increment), and otherwise moves to $(x', r + 1)$. -/
def skipTransitionKernel {n : ℕ} (p : ZMod n → ℝ) (x₀ r₀ x₁ r₁ : ZMod n) : ℝ :=
  if x₁ = x₀ then (if r₁ = r₀ then p x₀ else 0)
  else (if r₁ = r₀ + 1 then p x₁ else 0)

/-- The product distribution $\pi(x, r) = p(x) / n$ is stationary under the Markov transition
kernel `skipTransitionKernel p` for every input PMF $p$ on $\mathbb{Z}_n$. -/
theorem selfRandEncodeSkip_stationary {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (x₁ r₁ : ZMod n) :
    ∑ x₀ : ZMod n, ∑ r₀ : ZMod n,
        skipStationaryWeight p (x₀, r₀) * skipTransitionKernel p x₀ r₀ x₁ r₁ =
      skipStationaryWeight p (x₁, r₁) := by
  have hsplit : ∀ x₀ : ZMod n,
      (∑ r₀ : ZMod n, skipStationaryWeight p (x₀, r₀) * skipTransitionKernel p x₀ r₀ x₁ r₁) =
        if x₁ = x₀ then p x₁ * p x₁ / (n : ℝ) else p x₀ * p x₁ / (n : ℝ) := by
    intro x₀
    unfold skipStationaryWeight skipTransitionKernel
    split_ifs with hx
    · subst hx
      have hsingle : (∑ r₀ : ZMod n,
          p x₁ / (n : ℝ) * (if r₁ = r₀ then p x₁ else 0)) =
          p x₁ / (n : ℝ) * p x₁ := by
        rw [← Finset.mul_sum]
        have heq : (∑ r₀ : ZMod n, if r₁ = r₀ then p x₁ else 0) = p x₁ := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [heq]
      rw [hsingle]; ring
    · have hsingle : (∑ r₀ : ZMod n,
          p x₀ / (n : ℝ) * (if r₁ = r₀ + 1 then p x₁ else 0)) =
          p x₀ / (n : ℝ) * p x₁ := by
        rw [← Finset.mul_sum]
        have heq : (∑ r₀ : ZMod n, if r₁ = r₀ + 1 then p x₁ else 0) = p x₁ := by
          have : (∑ r₀ : ZMod n, if r₁ = r₀ + 1 then p x₁ else 0) =
              ∑ r₀ : ZMod n, if r₁ - 1 = r₀ then p x₁ else 0 := by
            refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
            have hiff : r₁ = r₀ + 1 ↔ r₁ - 1 = r₀ := ⟨fun h ↦ by rw [h]; ring,
              fun h ↦ by rw [← h]; ring⟩
            simp [hiff]
          rw [this]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [heq]
      rw [hsingle]; ring
  simp_rw [hsplit]
  have hconst : (∑ x₀ : ZMod n,
      (if x₁ = x₀ then p x₁ * p x₁ / (n : ℝ) else p x₀ * p x₁ / (n : ℝ))) =
      ∑ x₀ : ZMod n, p x₀ * p x₁ / (n : ℝ) := by
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    split_ifs with hx
    · subst hx; rfl
    · rfl
  rw [hconst]
  have hfactor : (∑ x₀ : ZMod n, p x₀ * p x₁ / (n : ℝ)) =
      (∑ x₀ : ZMod n, p x₀) * (p x₁ / (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_; ring
  rw [hfactor, hp_sum, one_mul]; rfl

/-- Under the stationary distribution $\pi(x, r) = p(x) / n$, the expected increment probability of
cell $j \in \mathrm{Fin}\,n$ at each step of `selfRandEncodeSkip` equals
$\frac{1}{n}(1 - \sum_x p(x)^2) \le \frac{1}{n}$, independent of $j$. -/
theorem selfRandEncodeSkip_stationary_writeProb {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) :
    (∑ x₀ : ZMod n, ∑ r₀ : ZMod n, ∑ x₁ : ZMod n,
        if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
        then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) =
      (1 / (n : ℝ)) * (1 - ∑ x : ZMod n, p x ^ 2) := by
  have hinner : ∀ x₀ x₁ : ZMod n,
      (∑ r₀ : ZMod n,
        if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
        then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) =
        if x₁ ≠ x₀ then p x₀ * p x₁ / (n : ℝ) else 0 := by
    intro x₀ x₁
    by_cases hne : x₁ ≠ x₀
    · have ht1 : (∑ r₀ : ZMod n,
          if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
          then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) =
          ∑ r₀ : ZMod n,
            if x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
            then skipStationaryWeight p (x₀, r₀) * p x₁ else 0 := by
        refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        simp [hne]
      rw [ht1, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      let target : ZMod n := ((j : ℕ) : ZMod n) - (x₁ - x₀) - 1
      have hsum : (∑ r₀ : ZMod n,
          if x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
          then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) =
          skipStationaryWeight p (x₀, target) * p x₁ := by
        have hcong : (∑ r₀ : ZMod n,
            if x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
            then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) =
            ∑ r₀ : ZMod n, if target = r₀ then skipStationaryWeight p (x₀, r₀) * p x₁ else 0 := by
          refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
          have hiff : x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n) ↔ target = r₀ := by
            dsimp [target]
            constructor
            · intro h; rw [← h]; ring
            · intro h; rw [← h]; ring
          simp [hiff]
        rw [hcong]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsum]; dsimp [skipStationaryWeight]; ring
    · have ht0 : (∑ r₀ : ZMod n,
          if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
          then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) = 0 := by
        refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
        simp [hne]
      rw [ht0, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hswap : ∀ x₀ : ZMod n,
      (∑ r₀ : ZMod n, ∑ x₁ : ZMod n,
        if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
        then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) =
      ∑ x₁ : ZMod n, ∑ r₀ : ZMod n,
        if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
        then skipStationaryWeight p (x₀, r₀) * p x₁ else 0 :=
    fun x₀ ↦ Finset.sum_comm
  simp_rw [hswap, hinner]
  have hdiff : ∀ x₀ : ZMod n,
      (∑ x₁ : ZMod n, if x₁ ≠ x₀ then p x₀ * p x₁ / (n : ℝ) else 0) =
        p x₀ / (n : ℝ) - p x₀ ^ 2 / (n : ℝ) := by
    intro x₀
    have hsplit : (∑ x₁ : ZMod n, if x₁ ≠ x₀ then p x₀ * p x₁ / (n : ℝ) else 0) +
        p x₀ ^ 2 / (n : ℝ) = ∑ x₁ : ZMod n, p x₀ * p x₁ / (n : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ
        (fun x₁ : ZMod n ↦ p x₀ * p x₁ / (n : ℝ)) (Finset.mem_univ x₀)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hcong : ∑ x₁ ∈ Finset.univ.erase x₀,
          (if x₁ ≠ x₀ then p x₀ * p x₁ / (n : ℝ) else 0) =
          ∑ x₁ ∈ Finset.univ.erase x₀, p x₀ * p x₁ / (n : ℝ) :=
        Finset.sum_congr rfl fun x₁ hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hcong, add_comm]; congr 1; ring
    have htot : (∑ x₁ : ZMod n, p x₀ * p x₁ / (n : ℝ)) = p x₀ / (n : ℝ) := by
      have hmul : (∑ x₁ : ZMod n, p x₀ * p x₁ / (n : ℝ)) =
          (p x₀ / (n : ℝ)) * ∑ x₁ : ZMod n, p x₁ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; ring
      rw [hmul, hp_sum, mul_one]
    linarith
  simp_rw [hdiff, Finset.sum_sub_distrib, ← Finset.sum_div, hp_sum]
  ring

theorem selfRandEncodeSkip_stationary_writeProb_le {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp_sum : ∑ x : ZMod n, p x = 1) (j : Fin n) :
    (∑ x₀ : ZMod n, ∑ r₀ : ZMod n, ∑ x₁ : ZMod n,
        if x₁ ≠ x₀ ∧ x₁ - x₀ + r₀ + 1 = ((j : ℕ) : ZMod n)
        then skipStationaryWeight p (x₀, r₀) * p x₁ else 0) ≤
      1 / (n : ℝ) := by
  rw [selfRandEncodeSkip_stationary_writeProb hp_sum j]
  have hsq : 0 ≤ ∑ x : ZMod n, p x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (p x)
  have hn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  nlinarith

end Papers.arxiv_0910_2005
