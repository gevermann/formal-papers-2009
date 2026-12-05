module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.OrderStatistic.Density
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Core System Definitions for Flash-Memory Modulation Codes

Shared definitions and `@[simp]` / `_def` API lemmas for Section II (*System Model*) and
Section V (*Simulation Results* loss factor $\eta$) of Fan Zhang and Henry D. Pfister,
*Modulation Codes for Flash Memory Based on Load-Balancing Theory* (`arXiv:0910.2005v1`).
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open MeasureTheory
open scoped BigOperators

/-! ### Section II-A: Cell States, Partial Order, and Modulation Codes -/

/-- A cell-state vector $\bar{s}_t = (s_t(0), \dots, s_t(n-1))$ for an $n$-cell, recording the
nonnegative integer charge level of each of the $n$ cells. -/
abbrev CellState (n : ℕ) : Type := Fin n → ℕ

/-- The all-zero initial cell-state vector $\bar{s}_0 = (0, \dots, 0)$ after a block erasure. -/
def zeroCellState (n : ℕ) : CellState n := fun _ ↦ 0

@[simp]
theorem zeroCellState_apply (n : ℕ) (i : Fin n) : zeroCellState n i = 0 := rfl

/-- The $\ell_1$ norm (total charge) $r_t = \|\bar{s}_t\|_1 = \sum_{i=0}^{n-1} s_t(i)$ of an
$n$-cell state vector. -/
def cellL1Norm {n : ℕ} (s : CellState n) : ℕ :=
  ∑ i : Fin n, s i

@[simp]
theorem cellL1Norm_zero (n : ℕ) : cellL1Norm (zeroCellState n) = 0 := by
  simp [cellL1Norm]

/-- Increment the charge level of cell `w` by `1`, leaving all other cells unchanged. -/
def incrCell {n : ℕ} (s : CellState n) (w : Fin n) : CellState n :=
  Function.update s w (s w + 1)

@[simp]
theorem incrCell_self {n : ℕ} (s : CellState n) (w : Fin n) :
    incrCell s w w = s w + 1 := by
  simp [incrCell]

@[simp]
theorem incrCell_ne {n : ℕ} (s : CellState n) {w i : Fin n} (h : i ≠ w) :
    incrCell s w i = s i := by
  simp [incrCell, h]

/-- A cell state $\bar{s}$ is within the operational $q$-level capacity if every cell has
charge level strictly less than $q$ (i.e., in $\{0, 1, \dots, q - 1\}$). -/
def IsWithinCapacity {n : ℕ} (q : ℕ) (s : CellState n) : Prop :=
  ∀ i : Fin n, s i < q

@[simp]
theorem isWithinCapacity_iff {n : ℕ} (q : ℕ) (s : CellState n) :
    IsWithinCapacity q s ↔ ∀ i : Fin n, s i < q := Iff.rfl

/-- A time-invariant encoder/decoder pair $(f, g)$ belongs to the valid modulation code class
$\mathcal{Q}$ (Section II-B.2) if decoding after encoding always recovers the written symbol
($g(f(\bar{s}, x)) = x$) and encoding never decreases any cell charge level
($f(\bar{s}, x) \succeq \bar{s}$). -/
structure IsValidModulationCode {n : ℕ} {α : Type*}
    (f : CellState n → α → CellState n) (g : CellState n → α) : Prop where
  decode_encode : ∀ (s : CellState n) (x : α), g (f s x) = x
  monotone_state : ∀ (s : CellState n) (x : α), s ≤ f s x

/-- The set $\mathcal{Q} = \{(f, g) \mid \forall \bar{s}, x,\, g(f(\bar{s}, x)) = x \text{ and }
f(\bar{s}, x) \succeq \bar{s}\}$ of all valid time-invariant encoder/decoder pairs. -/
def validModulationCodes (n : ℕ) (α : Type*) :
    Set ((CellState n → α → CellState n) × (CellState n → α)) :=
  {p | IsValidModulationCode p.1 p.2}

@[simp]
theorem mem_validModulationCodes_iff {n : ℕ} {α : Type*}
    {p : (CellState n → α → CellState n) × (CellState n → α)} :
    p ∈ validModulationCodes n α ↔ IsValidModulationCode p.1 p.2 :=
  Iff.rfl

/-- The cell-state trajectory $\bar{s}_t$ produced by iteratively applying the encoder $f$
to an input sequence $x_1, x_2, \dots$ (indexed as `x 0, x 1, ...` for steps $t = 1, 2, \dots$)
starting from initial state $\bar{s}_0$. -/
def stateTrajectory {n : ℕ} {α : Type*}
    (f : CellState n → α → CellState n) (s₀ : CellState n) (x : ℕ → α) : ℕ → CellState n
  | 0 => s₀
  | m + 1 => f (stateTrajectory f s₀ x m) (x m)

@[simp]
theorem stateTrajectory_zero {n : ℕ} {α : Type*}
    (f : CellState n → α → CellState n) (s₀ : CellState n) (x : ℕ → α) :
    stateTrajectory f s₀ x 0 = s₀ := rfl

@[simp]
theorem stateTrajectory_succ {n : ℕ} {α : Type*}
    (f : CellState n → α → CellState n) (s₀ : CellState n) (x : ℕ → α) (t : ℕ) :
    stateTrajectory f s₀ x (t + 1) = f (stateTrajectory f s₀ x t) (x t) := rfl

/-! ### Section II-B: Storage Efficiency, Total Information, Stopping Times, and Order Statistics -/

/-- General storage efficiency
$\gamma \triangleq \mathbb{E}\!\left[\frac{\sum_{i=1}^R I_i}{n(q-1)}\right]$ (Section II-B.1),
where $R(\omega)$ is the number of rewrites between two erasures and $I(\omega, i)$ is the
amount of information stored on the $i$-th rewrite. -/
noncomputable def generalStorageEfficiency {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n q : ℕ) (R : Ω → ℕ) (I : Ω → ℕ → ℝ) : ℝ :=
  (∫ ω, (∑ i ∈ Finset.range (R ω), I ω i) ∂μ) / ((n : ℝ) * ((q : ℝ) - 1))

/-- Storage efficiency $\gamma = \frac{\mathbb{E}[R] \cdot I_0}{n(q-1)}$ when each rewrite stores
a fixed amount $I_0$ of information (e.g., $I_0 = k \log_2 l$ bits for a uniform $k$-variable
over $\mathbb{Z}_l^k$). -/
noncomputable def storageEfficiency (n q : ℕ) (expectedRewrites infoPerWrite : ℝ) : ℝ :=
  (expectedRewrites * infoPerWrite) / ((n : ℝ) * ((q : ℝ) - 1))

theorem storageEfficiency_def (n q : ℕ) (expectedRewrites infoPerWrite : ℝ) :
    storageEfficiency n q expectedRewrites infoPerWrite =
      (expectedRewrites * infoPerWrite) / ((n : ℝ) * ((q : ℝ) - 1)) := rfl

/-- Equation (1) (`eq:total_info_ub`): upper bound $W = \sum_{i=1}^M R_i \log_2(l^k)$ on the total
amount of information stored across $M$ block-erasure cycles, where $R_i$ is the number of
rewrites between the $(i-1)$-th and $i$-th erasures. -/
noncomputable def totalInfoUpperBound (M l k : ℕ) (R : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, R i * Real.logb 2 ((l : ℝ) ^ k)

/-- The maximal charge level $d_i(t) = \max_{m \in \{0,\dots,n-1\}} s_t(m)$ of an $n$-cell at
time $t$. -/
def cellMaxCharge {n : ℕ} (s : CellState n) : ℕ :=
  Finset.univ.sup s

@[simp]
theorem cellMaxCharge_zero (n : ℕ) : cellMaxCharge (zeroCellState n) = 0 := by
  simp [cellMaxCharge, zeroCellState]

/-- The maximal charge level $d(t) = \max_{i \in \{1,\dots,N\}} d_i(t)$ across a block of $N$
$n$-cells at time $t$. -/
def blockMaxCharge {N n : ℕ} (block : Fin N → CellState n) : ℕ :=
  Finset.univ.sup fun i ↦ cellMaxCharge (block i)

/-- The stopping time $t_i \triangleq \min\{t \mid d_i(t) \ge q\}$ when the $i$-th $n$-cell
first reaches the threshold charge level $q$. -/
noncomputable def cellStoppingTime {n : ℕ} (q : ℕ) (traj : ℕ → CellState n)
    (h : ∃ t, q ≤ cellMaxCharge (traj t)) : ℕ :=
  Nat.find h

/-- The block erasure time $T \triangleq \min_{i \in \{1,\dots,N\}} t_i$ when the first
$n$-cell in a block of $N$ $n$-cells reaches charge level $q$, defined via the canonical
minimum order statistic `TauCeti.orderStatistic`. -/
def blockErasureTime {N : ℕ} [Nonempty (Fin N)] (t : Fin N → ℕ) : ℕ :=
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr ‹_›)⟩
  TauCeti.orderStatistic (0 : Fin N) t

@[simp]
theorem blockErasureTime_eq_inf' {N : ℕ} [Nonempty (Fin N)] (t : Fin N → ℕ) :
    blockErasureTime t = Finset.univ.inf' Finset.univ_nonempty t := by
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr ‹_›)⟩
  exact TauCeti.orderStatistic_zero t

/-- The survival function $(1 - F_t(x))^N$ of the block erasure time $T = \min_{i=1}^N t_i$
when $t_1, \dots, t_N$ are i.i.d. with common CDF $F_t$. -/
def minOrderStatSurvival (N : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - F x) ^ N

/-- The cumulative distribution function $F_T(x) = 1 - (1 - F_t(x))^N$ of $T = \min_{i=1}^N t_i$. -/
def minOrderStatCDF (N : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - (1 - F x) ^ N

/-- The probability density function $f_T(x) = N f_t(x) (1 - F_t(x))^{N-1}$ of
$T = \min_{i=1}^N t_i$ (Section II-B.2, Equation (4), `eq:opt`). -/
noncomputable def minOrderStatPDF (N : ℕ) (F f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if hN : 0 < N then ProbabilityTheory.orderStatisticPDFReal N ⟨0, hN⟩ F f x else 0

theorem minOrderStatPDF_def (N : ℕ) (F f : ℝ → ℝ) (x : ℝ) :
    minOrderStatPDF N F f x = (N : ℝ) * f x * (1 - F x) ^ (N - 1) := by
  cases N with
  | zero => simp [minOrderStatPDF]
  | succ n =>
    simp [minOrderStatPDF, ProbabilityTheory.orderStatisticPDFReal_zero]
    ring

/-- Equation (4) (`eq:opt`): expected block erasure time expressed as the first-moment integral
$\int N f_t(x) (1 - F_t(x))^{N-1} x\, dx$ of the minimum order-statistic density. -/
noncomputable def expectedErasureTimeIntegral (N : ℕ) (F f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, minOrderStatPDF N F f x * x

@[simp]
theorem minOrderStatPDF_one (F f : ℝ → ℝ) (x : ℝ) :
    minOrderStatPDF 1 F f x = f x := by
  simp [minOrderStatPDF_def]

@[simp]
theorem expectedErasureTimeIntegral_one (F f : ℝ → ℝ) :
    expectedErasureTimeIntegral 1 F f = ∫ x : ℝ, f x * x := by
  simp [expectedErasureTimeIntegral]

/-! ### Section II-C & Section V: Single-Cell Increment Predicate and Loss Factor $\eta$ -/

/-- A rewriting scheme uses *single-cell unit increments* at state `s` if for every input symbol
`x`, the new state `f s x` either equals `s` (no change) or equals `incrCell s i` for some cell
`i : Fin n` (a single cell level increased by $1$). -/
def IsSingleCellIncrementAt {n : ℕ} {α : Type*}
    (f : CellState n → α → CellState n) (s : CellState n) : Prop :=
  ∀ x : α, f s x = s ∨ ∃ i : Fin n, f s x = incrCell s i

/-- Section V loss factor $\eta \triangleq 1 - \frac{\mathbb{E}[R]}{n(q-1)}$, measuring the
expected fraction of cell charge levels that remain unused when a block erasure is triggered. -/
noncomputable def lossFactor (n q : ℕ) (expectedRewrites : ℝ) : ℝ :=
  1 - expectedRewrites / ((n : ℝ) * ((q : ℝ) - 1))

end Papers.arxiv_0910_2005
