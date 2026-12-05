module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_0910_2005.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Section II & Section V: Flash Memory System Model and Performance Metrics

Formalizes Section II (*System Model*, including `logb_two_natPow`) and Section V ($\eta$)
of `arXiv:0910.2005v1`.
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Section II-A: Cell States, Partial Order, and Modulation Codes -/

theorem cellL1Norm_mono {n : ℕ} {s₁ s₂ : CellState n} (h : s₁ ≤ s₂) :
    cellL1Norm s₁ ≤ cellL1Norm s₂ := Finset.sum_le_sum fun i _ ↦ h i

theorem le_incrCell {n : ℕ} (s : CellState n) (w : Fin n) : s ≤ incrCell s w :=
  fun i ↦ by by_cases h : i = w <;> simp [h]

@[simp]
theorem cellL1Norm_incrCell {n : ℕ} (s : CellState n) (w : Fin n) :
    cellL1Norm (incrCell s w) = cellL1Norm s + 1 := by
  change (∑ i : Fin n, Function.update s w (s w + 1) i) = (∑ i : Fin n, s i) + 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w), Function.update_self,
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ s]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ w)]
  change s w + 1 + ∑ x ∈ Finset.univ.erase w, s x = s w + ∑ x ∈ Finset.univ.erase w, s x + 1
  omega

theorem IsValidModulationCode.decode_stateTrajectory_succ {n : ℕ} {α : Type*}
    {f : CellState n → α → CellState n} {g : CellState n → α}
    (hfg : IsValidModulationCode f g) (s₀ : CellState n) (x : ℕ → α) (t : ℕ) :
    g (stateTrajectory f s₀ x (t + 1)) = x t := hfg.decode_encode _ _

theorem IsValidModulationCode.monotone_stateTrajectory {n : ℕ} {α : Type*}
    {f : CellState n → α → CellState n} {g : CellState n → α}
    (hfg : IsValidModulationCode f g) (s₀ : CellState n) (x : ℕ → α) :
    Monotone (stateTrajectory f s₀ x) :=
  monotone_nat_of_le_succ fun t ↦ hfg.monotone_state (stateTrajectory f s₀ x t) (x t)

/-! ### Section II-B.1 & II-B.2: Storage Efficiency $\gamma$ and Total Information $W$ -/

theorem generalStorageEfficiency_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n q : ℕ) (R : Ω → ℕ) (I₀ : ℝ) :
    generalStorageEfficiency μ n q R (fun _ _ ↦ I₀) =
      storageEfficiency n q (∫ ω, (R ω : ℝ) ∂μ) I₀ := by
  rw [storageEfficiency_def]
  change (∫ ω, (∑ _i ∈ Finset.range (R ω), I₀) ∂μ) / ((n : ℝ) * ((q : ℝ) - 1)) = _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_mul_const]

/-- Variable-information bound on general storage efficiency (Section II-B.1): if each rewrite
stores at most $I_0 \ge 0$ bits and $R(\omega) \le n(q - 1)$, then $\gamma \le I_0$. -/
theorem generalStorageEfficiency_le_infoPerWrite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n q : ℕ} (hn : 0 < n) (hq : 1 < q)
    (R : Ω → ℕ) (I : Ω → ℕ → ℝ) (I₀ : ℝ) (hI₀ : 0 ≤ I₀)
    (hI : ∀ ω i, i < R ω → I ω i ≤ I₀) (hR : ∀ ω, R ω ≤ n * (q - 1)) :
    generalStorageEfficiency μ n q R I ≤ I₀ := by
  have hden : 0 < (n : ℝ) * ((q : ℝ) - 1) :=
    mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr (Nat.one_lt_cast.mpr hq))
  change (∫ ω, (∑ i ∈ Finset.range (R ω), I ω i) ∂μ) / ((n : ℝ) * ((q : ℝ) - 1)) ≤ I₀
  rw [div_le_iff₀ hden]
  by_cases hint : Integrable (fun ω ↦ ∑ i ∈ Finset.range (R ω), I ω i) μ
  · have hbound : ∀ ω, (∑ i ∈ Finset.range (R ω), I ω i) ≤ I₀ * ((n : ℝ) * ((q : ℝ) - 1)) := by
      intro ω
      have hsum : (∑ i ∈ Finset.range (R ω), I ω i) ≤ (R ω : ℝ) * I₀ :=
        (Finset.sum_le_sum fun i hi ↦ hI ω i (Finset.mem_range.mp hi)).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hR_cast : (R ω : ℝ) ≤ (n : ℝ) * ((q : ℝ) - 1) := by
        have hcast : ((n * (q - 1) : ℕ) : ℝ) = (n : ℝ) * ((q : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one]
        rw [← hcast]
        exact Nat.cast_le.mpr (hR ω)
      exact (hsum.trans (mul_le_mul_of_nonneg_right hR_cast hI₀)).trans_eq (mul_comm _ _)
    simpa using integral_mono hint (integrable_const (I₀ * ((n : ℝ) * ((q : ℝ) - 1)))) hbound
  · rw [integral_undef hint]
    exact mul_nonneg hI₀ hden.le

/-- Variable-information bound, Equation (6) (`eq:storage_efficiency_bound2`):
$\gamma \le \log_2(kl)$ when each rewrite stores at most $\log_2(kl)$ bits and
$R(\omega) \le n(q - 1)$. -/
theorem generalStorageEfficiency_le_logb_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n q k l : ℕ}
    (hn : 0 < n) (hq : 1 < q) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (R : Ω → ℕ) (I : Ω → ℕ → ℝ)
    (hI : ∀ ω i, i < R ω → I ω i ≤ Real.logb 2 ((k : ℝ) * (l : ℝ)))
    (hR : ∀ ω, R ω ≤ n * (q - 1)) :
    generalStorageEfficiency μ n q R I ≤ Real.logb 2 ((k : ℝ) * (l : ℝ)) := by
  refine generalStorageEfficiency_le_infoPerWrite μ hn hq R I
    (Real.logb 2 ((k : ℝ) * (l : ℝ))) ?_ hI hR
  rw [Real.logb]
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg (by norm_num))
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hl' : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  exact (le_of_eq (one_mul (1 : ℝ)).symm).trans
    (mul_le_mul hk' hl' zero_le_one (Nat.cast_nonneg k))

/-- Variable-information bound, Equation (7) (`eq:storage_efficiency_bound`):
$\gamma \le k \log_2 l$ when each rewrite stores at most $k \log_2 l$ bits and
$R(\omega) \le n(q - 1)$. -/
theorem generalStorageEfficiency_le_mul_logb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n q k l : ℕ}
    (hn : 0 < n) (hq : 1 < q) (hl : 1 ≤ l)
    (R : Ω → ℕ) (I : Ω → ℕ → ℝ)
    (hI : ∀ ω i, i < R ω → I ω i ≤ (k : ℝ) * Real.logb 2 (l : ℝ))
    (hR : ∀ ω, R ω ≤ n * (q - 1)) :
    generalStorageEfficiency μ n q R I ≤ (k : ℝ) * Real.logb 2 (l : ℝ) := by
  refine generalStorageEfficiency_le_infoPerWrite μ hn hq R I
    ((k : ℝ) * Real.logb 2 (l : ℝ)) ?_ hI hR
  rw [Real.logb]
  exact mul_nonneg (Nat.cast_nonneg k)
    (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hl)) (Real.log_nonneg (by norm_num)))

theorem logb_two_natPow (l k : ℕ) :
    Real.logb 2 ((l : ℝ) ^ k) = (k : ℝ) * Real.logb 2 (l : ℝ) := Real.logb_pow 2 (l : ℝ) k

theorem totalInfoUpperBound_eq_sum_mul (M l k : ℕ) (R : Fin M → ℝ) :
    totalInfoUpperBound M l k R = (∑ i : Fin M, R i) * ((k : ℝ) * Real.logb 2 (l : ℝ)) := by
  change (∑ i : Fin M, R i * Real.logb 2 ((l : ℝ) ^ k)) = _
  simp only [← Finset.sum_mul, logb_two_natPow]

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, (∫ ω, f i ω ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s); simp_rw [Finset.sum_insert ha]
    exact ⟨ha'.add h1, by rw [integral_add ha' h1, h2]⟩

/-- Equation (2) (`eq:opt2-1`): expected total information stored across $M$ erasure cycles. -/
theorem integral_totalInfoUpperBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M l k : ℕ) (R : Fin M → Ω → ℝ) (expectedR : ℝ)
    (hInt : ∀ i : Fin M, Integrable (R i) μ) (hMean : ∀ i : Fin M, (∫ ω, R i ω ∂μ) = expectedR) :
    (∫ ω, totalInfoUpperBound M l k (fun i ↦ R i ω) ∂μ) =
      (M : ℝ) * expectedR * ((k : ℝ) * Real.logb 2 (l : ℝ)) := by
  simp_rw [totalInfoUpperBound_eq_sum_mul]
  rw [integral_mul_const, (integral_finset_sum_real μ Finset.univ R fun i _ ↦ hInt i).2]
  simp [hMean, mul_assoc]

/-- Law of large numbers (`flashcodes.tex:245-246`): almost-sure convergence
$W_M / M \to \mathbb{E}[R_0]\, k \log_2 l$. -/
theorem tendsto_totalInfoUpperBound_div_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (l k : ℕ) (R : ℕ → Ω → ℝ)
    (hint : Integrable (R 0) μ) (hindep : Pairwise (fun i j ↦ R i ⟂ᵢ[μ] R j))
    (hident : ∀ i, IdentDistrib (R i) (R 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦
      totalInfoUpperBound M l k (fun i : Fin M ↦ R i ω) / (M : ℝ))
      atTop (nhds ((∫ ω', R 0 ω' ∂μ) * ((k : ℝ) * Real.logb 2 (l : ℝ)))) := by
  filter_upwards [strong_law_ae R hint hindep hident] with ω hω
  refine (hω.mul_const ((k : ℝ) * Real.logb 2 (l : ℝ))).congr fun M ↦ ?_
  rw [totalInfoUpperBound_eq_sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ R i ω) M, smul_eq_mul]
  ring

/-! ### Section II-B.2: Cell/Block Maximal Charge, Stopping Times $t_i, T$, and Equation (3) -/

theorem le_cellMaxCharge {n : ℕ} (s : CellState n) (m : Fin n) : s m ≤ cellMaxCharge s :=
  Finset.le_sup (Finset.mem_univ m)

theorem cellMaxCharge_le_iff {n : ℕ} (s : CellState n) (B : ℕ) :
    cellMaxCharge s ≤ B ↔ ∀ m : Fin n, s m ≤ B :=
  Finset.sup_le_iff.trans ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

theorem cellMaxCharge_mono {n : ℕ} {s₁ s₂ : CellState n} (h : s₁ ≤ s₂) :
    cellMaxCharge s₁ ≤ cellMaxCharge s₂ := Finset.sup_mono_fun fun m _ ↦ h m

theorem cellMaxCharge_incrCell_le {n : ℕ} (s : CellState n) (w : Fin n) :
    cellMaxCharge (incrCell s w) ≤ cellMaxCharge s + 1 := by
  rw [cellMaxCharge_le_iff]; intro m; by_cases hm : m = w
  · subst hm; simp only [incrCell_self]; exact Nat.add_le_add_right (le_cellMaxCharge s m) 1
  · simp only [incrCell_ne s hm]; exact (le_cellMaxCharge s m).trans (Nat.le_succ _)

theorem cellMaxCharge_le_blockMaxCharge {N n : ℕ} (block : Fin N → CellState n) (i : Fin N) :
    cellMaxCharge (block i) ≤ blockMaxCharge block :=
  Finset.le_sup (f := fun j ↦ cellMaxCharge (block j)) (Finset.mem_univ i)

theorem blockMaxCharge_le_iff {N n : ℕ} (block : Fin N → CellState n) (B : ℕ) :
    blockMaxCharge block ≤ B ↔ ∀ i : Fin N, cellMaxCharge (block i) ≤ B :=
  Finset.sup_le_iff.trans ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem q_le_cellMaxCharge_cellStoppingTime {n : ℕ} (q : ℕ) (traj : ℕ → CellState n)
    (h : ∃ t, q ≤ cellMaxCharge (traj t)) :
    q ≤ cellMaxCharge (traj (cellStoppingTime q traj h)) := Nat.find_spec h

theorem cellMaxCharge_lt_of_lt_cellStoppingTime {n : ℕ} (q : ℕ) (traj : ℕ → CellState n)
    (h : ∃ t, q ≤ cellMaxCharge (traj t)) {t : ℕ} (ht : t < cellStoppingTime q traj h) :
    cellMaxCharge (traj t) < q := not_le.mp (Nat.find_min h ht)

/-- Under unit-step increments from $\bar{s}_0 = 0$ with $q \ge 1$, $d_i(t_i) = q$ exactly. -/
theorem cellMaxCharge_cellStoppingTime_eq {n : ℕ} (q : ℕ) (hq : 1 ≤ q) (traj : ℕ → CellState n)
    (h0 : cellMaxCharge (traj 0) = 0)
    (hstep : ∀ t, cellMaxCharge (traj (t + 1)) ≤ cellMaxCharge (traj t) + 1)
    (h : ∃ t, q ≤ cellMaxCharge (traj t)) :
    cellMaxCharge (traj (cellStoppingTime q traj h)) = q := by
  have hge := q_le_cellMaxCharge_cellStoppingTime q traj h
  rcases eq_or_ne (cellStoppingTime q traj h) 0 with hz | hp
  · exfalso; rw [hz, h0] at hge; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp; rw [Nat.succ_eq_add_one] at hk
    have hlt := cellMaxCharge_lt_of_lt_cellStoppingTime q traj h (t := k) (by omega)
    have hle := hstep k; rw [hk] at hge ⊢; omega

theorem blockErasureTime_le {N : ℕ} [Nonempty (Fin N)] (t : Fin N → ℕ) (i : Fin N) :
    blockErasureTime t ≤ t i :=
  blockErasureTime_eq_inf' t ▸ Finset.inf'_le t (Finset.mem_univ i)

theorem le_blockErasureTime_iff {N : ℕ} [Nonempty (Fin N)] (t : Fin N → ℕ) (m : ℕ) :
    m ≤ blockErasureTime t ↔ ∀ i : Fin N, m ≤ t i := by
  rw [blockErasureTime_eq_inf']
  exact (Finset.le_inf'_iff Finset.univ_nonempty t).trans
    ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem blockMaxCharge_lt_of_lt_blockErasureTime {N n : ℕ} [Nonempty (Fin N)] (q : ℕ)
    (traj : Fin N → ℕ → CellState n) (h : ∀ i : Fin N, ∃ t, q ≤ cellMaxCharge (traj i t))
    {m : ℕ} (hm : m < blockErasureTime (fun i ↦ cellStoppingTime q (traj i) (h i))) :
    blockMaxCharge (fun i ↦ traj i m) < q := by
  have hlt : ∀ i : Fin N, cellMaxCharge (traj i m) < q := fun i ↦
    cellMaxCharge_lt_of_lt_cellStoppingTime q (traj i) (h i) (hm.trans_le (blockErasureTime_le _ i))
  obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›; have hq : 0 < q := (Nat.zero_le _).trans_lt (hlt i₀)
  have hle : blockMaxCharge (fun i ↦ traj i m) ≤ q - 1 :=
    (blockMaxCharge_le_iff _ _).mpr fun i ↦ Nat.le_sub_one_of_lt (hlt i); omega

theorem q_le_blockMaxCharge_blockErasureTime {N n : ℕ} [Nonempty (Fin N)] (q : ℕ)
    (traj : Fin N → ℕ → CellState n) (h : ∀ i : Fin N, ∃ t, q ≤ cellMaxCharge (traj i t)) :
    q ≤ blockMaxCharge (fun i ↦
      traj i (blockErasureTime (fun j ↦ cellStoppingTime q (traj j) (h j)))) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ cellStoppingTime q (traj j) (h j))
  refine (le_trans ?_ (cellMaxCharge_le_blockMaxCharge _ i₀))
  rw [blockErasureTime_eq_inf', hi₀]
  exact q_le_cellMaxCharge_cellStoppingTime q (traj i₀) (h i₀)

/-- Equation (3) (`eq:opt3`): $\mathbb{E}[R] = N \mathbb{E}[T]$ for
$R(\omega) = N \cdot T(\omega)$. -/
theorem expectedRewrites_eq_mul_expectedErasureTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (T : Ω → ℝ) :
    (∫ ω, (N : ℝ) * T ω ∂μ) = (N : ℝ) * (∫ ω, T ω ∂μ) := integral_const_mul (N : ℝ) T

/-- Stopping-time specialization of Equation (3) (`eq:opt3`) for block trajectories `traj`. -/
theorem expectedRewrites_blockStoppingTime_eq {N n q : ℕ} [Nonempty (Fin N)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (traj : Fin N → Ω → ℕ → CellState n)
    (h : ∀ i ω, ∃ t, q ≤ cellMaxCharge (traj i ω t)) :
    (∫ ω, ((N * blockErasureTime (fun i ↦ cellStoppingTime q (traj i ω) (h i ω)) : ℕ) : ℝ)
        ∂P) =
      (N : ℝ) * (∫ ω, (blockErasureTime (fun i ↦ cellStoppingTime q (traj i ω) (h i ω)) : ℝ)
        ∂P) := by
  simp_rw [Nat.cast_mul]; exact expectedRewrites_eq_mul_expectedErasureTime P N _

/-! ### Section II-B.2: Minimum Order-Statistic Distribution (Eqs. (4)–(5), `eq:opt`, `eq:opt2`) -/

private theorem minOrderStatSurvival_def (N : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    minOrderStatSurvival N F x = (1 - F x) ^ N := rfl
private theorem minOrderStatCDF_def (N : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    minOrderStatCDF N F x = 1 - (1 - F x) ^ N := rfl

theorem hasDerivAt_minOrderStatCDF (N : ℕ) {F f : ℝ → ℝ} {x : ℝ} (hF : HasDerivAt F (f x) x) :
    HasDerivAt (minOrderStatCDF N F) (minOrderStatPDF N F f x) x := by
  rw [minOrderStatPDF_def]
  change HasDerivAt (fun y ↦ 1 - (1 - F y) ^ N) ((N : ℝ) * f x * (1 - F x) ^ (N - 1)) x
  convert ((hF.const_sub (1 : ℝ)).pow N).const_sub (1 : ℝ) using 1; ring

theorem measure_pi_forall_gt_eq_pow (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Measure.pi (fun _ : Fin N ↦ μ) {ω : Fin N → ℝ | ∀ i : Fin N, x < ω i} =
      (μ (Set.Ioi x)) ^ N := by
  rw [show {ω : Fin N → ℝ | ∀ i : Fin N, x < ω i} =
      Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioi x) by ext ω; simp [Set.mem_pi], Measure.pi_pi]
  simp

private theorem sum_Icc_one_choose_mul_pow (N : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Icc 1 N, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) = 1 - (1 - p) ^ N := by
  have hbin : (p + (1 - p)) ^ N =
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
    rw [add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [add_sub_cancel, one_pow, show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext j; simp; omega, Finset.sum_insert (by simp)] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero] at hbin
  linarith

theorem cdf_map_orderStatistic_zero_eq {N : ℕ} (hN : 0 < N) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x : ℝ) :
    cdf ((Measure.pi fun _ : Fin N ↦ μ).map (TauCeti.orderStatistic ⟨0, hN⟩)) x =
      minOrderStatCDF N (cdf μ) x := by
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi]; exact sum_Icc_one_choose_mul_pow N (cdf μ x)

theorem measureReal_orderStatistic_zero_le_eq {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω) ≤ x} =
      minOrderStatCDF N (cdf μ) x := by
  rw [TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid hindep hlaw ⟨0, hN⟩ x,
    ← TauCeti.Probability.cdf_map_orderStatistic_pi]
  exact cdf_map_orderStatistic_zero_eq hN μ x

theorem measureReal_lt_orderStatistic_zero_eq {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | x < TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω)} =
      minOrderStatSurvival N (cdf μ) x := by
  have hnull : NullMeasurableSet {ω | TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω) ≤ x} P :=
    ((TauCeti.measurable_orderStatistic ⟨0, hN⟩).comp_aemeasurable
      (hindep.hasLaw_pi hlaw).aemeasurable).nullMeasurable measurableSet_Iic
  rw [show {ω | x < TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω)} =
      {ω | TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω) ≤ x}ᶜ by
        ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le],
    measureReal_compl₀ hnull, probReal_univ, measureReal_orderStatistic_zero_le_eq hN hindep hlaw x]
  simp only [minOrderStatCDF_def, minOrderStatSurvival_def, sub_sub_cancel]

theorem minOrderStatSurvival_eq_one_of_cdf_eq_zero (N : ℕ) {F : ℝ → ℝ} {x : ℝ}
    (hx : F x = 0) : minOrderStatSurvival N F x = 1 := by simp [minOrderStatSurvival_def, hx]

theorem tendsto_minOrderStatSurvival_atTop_zero {F : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < F x) (hle : F x ≤ 1) :
    Tendsto (fun N : ℕ ↦ minOrderStatSurvival N F x) atTop (nhds 0) := by
  change Tendsto (fun N : ℕ ↦ (1 - F x) ^ N) atTop (nhds 0)
  apply tendsto_pow_atTop_nhds_zero_of_lt_one <;> linarith

theorem tendsto_minOrderStatCDF_atTop_one {F : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < F x) (hle : F x ≤ 1) :
    Tendsto (fun N : ℕ ↦ minOrderStatCDF N F x) atTop (nhds 1) := by
  simpa [minOrderStatCDF_def, minOrderStatSurvival_def] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_minOrderStatSurvival_atTop_zero hpos hle)

/-- Survival-tail identity on $[t_{\min}, b]$ (Section II-B.2, Equation (4), `eq:opt`). -/
theorem intervalIntegral_minOrderStatPDF_mul_eq {N : ℕ} (hN : 1 ≤ N)
    {F f : ℝ → ℝ} {tMin b : ℝ} (htb : tMin ≤ b) (hF0 : F tMin = 0) (hF1 : F b = 1)
    (hF_cont : ContinuousOn F (Set.Icc tMin b))
    (hderiv : ∀ x ∈ Set.Ioo tMin b, HasDerivAt F (f x) x)
    (hf_cont : ContinuousOn f (Set.Icc tMin b)) :
    (∫ x in tMin..b, minOrderStatPDF N F f x * x) =
      tMin + ∫ x in tMin..b, minOrderStatSurvival N F x := by
  have hsc : ContinuousOn (minOrderStatSurvival N F) (Set.Icc tMin b) :=
    (continuousOn_const.sub hF_cont).pow N
  have hpc : ContinuousOn (fun x ↦ minOrderStatPDF N F f x * x) (Set.Icc tMin b) := by
    simp only [minOrderStatPDF_def]
    exact ((continuousOn_const.mul hf_cont).mul
      ((continuousOn_const.sub hF_cont).pow (N - 1))).mul continuousOn_id
  have hGc : ContinuousOn (fun y ↦ -y * (1 - F y) ^ N) (Set.Icc tMin b) :=
    continuousOn_id.neg.mul ((continuousOn_const.sub hF_cont).pow N)
  have hG : ∀ x ∈ Set.Ioo tMin b, HasDerivAt (fun y ↦ -y * (1 - F y) ^ N)
      (minOrderStatPDF N F f x * x - minOrderStatSurvival N F x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y ↦ (1 - F y) ^ N)
        ((N : ℝ) * (1 - F x) ^ (N - 1) * (-f x)) x := ((hderiv x hx).const_sub 1).pow N
    convert h1.mul h2 using 1; simp only [minOrderStatPDF_def, minOrderStatSurvival_def]; ring
  have hpi : IntervalIntegrable (fun x ↦ minOrderStatPDF N F f x * x) volume tMin b :=
    hpc.intervalIntegrable_of_Icc htb
  have hsi : IntervalIntegrable (minOrderStatSurvival N F) volume tMin b :=
    hsc.intervalIntegrable_of_Icc htb
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb hGc hG (hpi.sub hsi)
  have hsub : -b * (1 - F b) ^ N - -tMin * (1 - F tMin) ^ N = tMin := by
    rw [hF1, hF0, sub_self, zero_pow (by omega), sub_zero, one_pow]; ring
  rw [hsub, intervalIntegral.integral_sub hpi hsi] at hftc
  linarith

/-- Equation (4) (`eq:opt`): $\mathbb{E}[\min_i X_i] = \int N f(x) (1 - F(x))^{N-1} x\, dx$. -/
theorem integral_orderStatistic_zero_eq_expectedErasureTimeIntegral
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin N → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {f : ℝ → ℝ} {tMin b : ℝ}
    (htMin : 0 ≤ tMin) (htb : tMin ≤ b) (hF0 : cdf μ tMin = 0) (hF1 : cdf μ b = 1)
    (hF_cont : ContinuousOn (cdf μ) (Set.Icc tMin b))
    (hderiv : ∀ x ∈ Set.Ioo tMin b, HasDerivAt (cdf μ) (f x) x)
    (hf_cont : ContinuousOn f (Set.Icc tMin b))
    (hf_supp : ∀ x, x ∉ Set.Icc tMin b → f x = 0) :
    (∫ ω, TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω) ∂P) =
      expectedErasureTimeIntegral N (cdf μ) f := by
  let Y : Ω → ℝ := fun ω ↦ TauCeti.orderStatistic ⟨0, hN⟩ (fun i ↦ X i ω)
  have hN0 : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hYm : AEMeasurable Y P := (TauCeti.measurable_orderStatistic ⟨0, hN⟩).comp_aemeasurable
    (hindep.hasLaw_pi hlaw).aemeasurable
  have hY_gt : ∀ᵐ ω ∂P, tMin < Y ω := by
    rw [ae_iff, ← measureReal_eq_zero_iff]; simp_rw [not_lt]
    rw [measureReal_orderStatistic_zero_le_eq hN0 hindep hlaw tMin, minOrderStatCDF_def, hF0]; simp
  have hY_le : ∀ᵐ ω ∂P, Y ω ≤ b := by
    rw [ae_iff, ← measureReal_eq_zero_iff]; simp_rw [not_le]
    rw [measureReal_lt_orderStatistic_zero_eq hN0 hindep hlaw b, minOrderStatSurvival_def, hF1]
    simp [zero_pow (by omega : N ≠ 0)]
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 b)
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let g : Ω → ℝ → ℝ := fun ω x ↦ if x < Y ω then 1 else 0
  have hg_int : Integrable (Function.uncurry g) (P.prod ν) := by
    have hgm : Function.uncurry g =
        fun p : Ω × ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Y p.1 - p.2) := by
      ext ⟨ω, x⟩; simp [g, Set.indicator_apply, sub_pos]
    refine Integrable.of_bound (hgm ▸ ((measurable_const.indicator
      measurableSet_Ioi).comp_aemeasurable ((hYm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).sub measurable_snd.aemeasurable)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun p ↦ by dsimp [Function.uncurry, g]; split_ifs <;> norm_num)
  have hlhs : (∫ ω, Y ω ∂P) = ∫ ω, ∫ x, g ω x ∂ν ∂P := by
    refine integral_congr_ae ?_; filter_upwards [hY_gt, hY_le] with ω hgt hle
    have hgω : (fun x ↦ g ω x) = (Set.Iio (Y ω)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; simp [g, Set.indicator_apply]
    have hinter : Set.Iio (Y ω) ∩ Set.Ioc 0 b = Set.Ioo 0 (Y ω) := by
      ext x; exact ⟨fun ⟨hxY, hx0, _⟩ ↦ ⟨hx0, hxY⟩,
        fun ⟨hx0, hxY⟩ ↦ ⟨hxY, hx0, (hxY.trans_le hle).le⟩⟩
    rw [hgω, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply' measurableSet_Ioc, hinter, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal (htMin.trans hgt.le)]
  have hrhs : (∫ x, ∫ ω, g ω x ∂P ∂ν) = ∫ x in Set.Ioc 0 b, minOrderStatSurvival N (cdf μ) x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    have hg_x : (fun ω ↦ g ω x) = ({ω | x < Y ω}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [g, Set.indicator_apply]
    rw [hg_x, integral_indicator₀ (s := {ω | x < Y ω}) (hYm.nullMeasurable measurableSet_Ioi),
      setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_lt_orderStatistic_zero_eq hN0 hindep hlaw x
  have hcon : Set.EqOn (minOrderStatSurvival N (cdf μ)) (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 tMin) :=
    fun x hx ↦ by simp [minOrderStatSurvival_def,
      le_antisymm (hF0 ▸ monotone_cdf μ hx.2) (cdf_nonneg μ x)]
  have h1 : IntegrableOn (minOrderStatSurvival N (cdf μ)) (Set.Ioc 0 tMin) :=
    (integrableOn_const (by simp [Real.volume_Ioc]) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 tMin)).congr_fun
      (fun x hx ↦ (hcon hx).symm) measurableSet_Ioc
  have h2 : IntegrableOn (minOrderStatSurvival N (cdf μ)) (Set.Ioc tMin b) :=
    ((continuousOn_const.sub hF_cont).pow N).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit : (∫ x in Set.Ioc 0 b, minOrderStatSurvival N (cdf μ) x) =
      tMin + ∫ x in tMin..b, minOrderStatSurvival N (cdf μ) x := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc htMin htb, setIntegral_union (Set.disjoint_left.mpr fun _ a c ↦
        (a.2.trans_lt c.1).false) measurableSet_Ioc h1 h2, setIntegral_congr_fun
      measurableSet_Ioc hcon, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal htMin, intervalIntegral.integral_of_le htb]
  rw [hlhs, MeasureTheory.integral_integral_swap hg_int, hrhs, hsplit,
    ← intervalIntegral_minOrderStatPDF_mul_eq hN htb hF0 hF1 hF_cont hderiv hf_cont,
    intervalIntegral.integral_of_le htb, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [minOrderStatPDF_def, hf_supp x hx]

/-- Equation (5) (`eq:opt2`): specialization of Equation (4) (`eq:opt`) at $N = 1$. -/
theorem integral_orderStatistic_one_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hlaw : HasLaw X μ P) {f : ℝ → ℝ} {tMin b : ℝ}
    (htMin : 0 ≤ tMin) (htb : tMin ≤ b) (hF0 : cdf μ tMin = 0) (hF1 : cdf μ b = 1)
    (hF_cont : ContinuousOn (cdf μ) (Set.Icc tMin b))
    (hderiv : ∀ x ∈ Set.Ioo tMin b, HasDerivAt (cdf μ) (f x) x)
    (hf_cont : ContinuousOn f (Set.Icc tMin b))
    (hf_supp : ∀ x, x ∉ Set.Icc tMin b → f x = 0) : (∫ ω, X ω ∂P) = ∫ x : ℝ, f x * x := by
  have hindep : iIndepFun (fun _ : Fin 1 ↦ X) P := by
    rw [iIndepFun_iff]; intro s E _; rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · rw [show s = {0} by ext j; simp [Fin.eq_zero j, Fin.eq_zero i ▸ hi]]; simp
  have h := integral_orderStatistic_zero_eq_expectedErasureTimeIntegral (N := 1) le_rfl
    hindep (fun _ ↦ hlaw) htMin htb hF0 hF1 hF_cont hderiv hf_cont hf_supp
  simp_rw [show ∀ ω, TauCeti.orderStatistic ⟨0, Nat.one_pos⟩ (fun _ : Fin 1 ↦ X ω) = X ω by
    intro ω; change TauCeti.orderStatistic (0 : Fin 1) (fun _ : Fin 1 ↦ X ω) = X ω
    rw [TauCeti.orderStatistic_zero]; simp, expectedErasureTimeIntegral_one] at h; exact h

/-- Non-vacuity witness for `integral_orderStatistic_zero_eq_expectedErasureTimeIntegral` using
$N = 2$ i.i.d. `uniformMeasure 1 2` coordinates, evaluating both sides to $4 / 3$. -/
theorem integral_orderStatistic_zero_uniform_witness :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 1 2
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
    let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (1 : ℝ) 2 then (1 : ℝ) else 0
    (∫ ω, TauCeti.orderStatistic (0 : Fin 2) (fun i ↦ ω i) ∂P) =
        expectedErasureTimeIntegral 2 (cdf μ) f ∧
      expectedErasureTimeIntegral 2 (cdf μ) f = 4 / 3 := by
  intro μ P f
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hindep : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq⟩
  have hcdf_eq : ∀ x ∈ Set.Icc (1 : ℝ) 2, cdf μ x = x - 1 := fun x hx ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 2)]
    split_ifs with h1 h2
    · have : x = 1 := le_antisymm h1 hx.1
      subst this; norm_num
    · have : x = 2 := le_antisymm hx.2 h2
      subst this; norm_num
    · norm_num
  have hF0 : cdf μ 1 = 0 := by rw [hcdf_eq 1 (by norm_num)]; norm_num
  have hF1 : cdf μ 2 = 1 := by rw [hcdf_eq 2 (by norm_num)]; norm_num
  have hF_cont : ContinuousOn (cdf μ) (Set.Icc 1 2) :=
    (continuousOn_id.sub continuousOn_const).congr fun x hx ↦ hcdf_eq x hx
  have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt (cdf μ) (f x) x := fun x hx ↦ by
    simp only [f, Set.Ioo_subset_Icc_self hx, ↓reduceIte]
    exact ((hasDerivAt_id x).sub_const 1).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        hcdf_eq y (Set.Ioo_subset_Icc_self hy))
  have hf_cont : ContinuousOn f (Set.Icc 1 2) :=
    (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ by dsimp only [f]; split_ifs; rfl
  have hf_supp : ∀ x, x ∉ Set.Icc (1 : ℝ) 2 → f x = 0 := fun x hx ↦ by
    dsimp only [f]; split_ifs; rfl
  have h_eq := integral_orderStatistic_zero_eq_expectedErasureTimeIntegral (N := 2) (by omega)
    hindep hlaw (by norm_num) (by norm_num) hF0 hF1 hF_cont hderiv hf_cont hf_supp
  refine ⟨h_eq, ?_⟩
  change (∫ x : ℝ, minOrderStatPDF 2 (cdf μ) f x * x) = 4 / 3
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (1 : ℝ) 2)
      (fun x hx ↦ by simp [minOrderStatPDF_def, hf_supp x hx]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    intervalIntegral_minOrderStatPDF_mul_eq (by omega) (by norm_num) hF0 hF1 hF_cont hderiv hf_cont]
  have hsurv : (∫ x in (1 : ℝ)..2, minOrderStatSurvival 2 (cdf μ) x) =
      ∫ x in (1 : ℝ)..2, (2 - x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    rw [minOrderStatSurvival_def, hcdf_eq x hx]
    ring
  have hftc : (∫ x in (1 : ℝ)..2, (2 - x) ^ 2) =
      (-(2 - (2 : ℝ)) ^ 3 / 3) - (-(2 - (1 : ℝ)) ^ 3 / 3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ -(2 - y) ^ 3 / 3) (f' := fun y : ℝ ↦ (2 - y) ^ 2) (fun x _ ↦ ?_)
      ((continuousOn_const.sub continuousOn_id).pow 2).intervalIntegrable
    have h2 := (((hasDerivAt_id' x).const_sub 2).pow 3).neg.div_const 3
    convert h2 using 1
    ring
  rw [hsurv, hftc]
  norm_num

/-- **$N \gg 1$ worst-case convergence on $[t_{\min}, b]$** (Section II-B.2, lines 292–294). -/
theorem tendsto_intervalIntegral_minOrderStatPDF_mul_atTop
    {F f : ℝ → ℝ} {tMin b : ℝ} (htb : tMin ≤ b) (hF0 : F tMin = 0) (hF1 : F b = 1)
    (hF_cont : ContinuousOn F (Set.Icc tMin b))
    (hderiv : ∀ x ∈ Set.Ioo tMin b, HasDerivAt F (f x) x)
    (hf_cont : ContinuousOn f (Set.Icc tMin b))
    (hF_pos : ∀ x ∈ Set.Ioc tMin b, 0 < F x ∧ F x ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∫ x in tMin..b, minOrderStatPDF N F f x * x) atTop (nhds tMin) := by
  have htail : Tendsto (fun N : ℕ ↦ ∫ x in tMin..b, minOrderStatSurvival N F x) atTop (nhds 0) := by
    simp_rw [intervalIntegral.integral_of_le htb]
    rw [show (0 : ℝ) = ∫ _ in Set.Ioc tMin b, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (((continuousOn_const.sub hF_cont).pow N).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (integrableOn_const (by simp [Real.volume_Ioc])) ?_ ?_
    · intro N; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [minOrderStatSurvival_def, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by linarith [(hF_pos x hx).2]) N)]
      exact pow_le_one₀ (by linarith [(hF_pos x hx).2]) (by linarith [(hF_pos x hx).1])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact tendsto_minOrderStatSurvival_atTop_zero (hF_pos x hx).1 (hF_pos x hx).2
  have hsum := tendsto_const_nhds (x := tMin) |>.add htail; rw [add_zero] at hsum
  exact hsum.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦
    (intervalIntegral_minOrderStatPDF_mul_eq hN htb hF0 hF1 hF_cont hderiv hf_cont).symm)

theorem tendsto_expectedErasureTimeIntegral_atTop
    {F f : ℝ → ℝ} {tMin b : ℝ} (htb : tMin ≤ b) (hF0 : F tMin = 0) (hF1 : F b = 1)
    (hF_cont : ContinuousOn F (Set.Icc tMin b))
    (hderiv : ∀ x ∈ Set.Ioo tMin b, HasDerivAt F (f x) x)
    (hf_cont : ContinuousOn f (Set.Icc tMin b))
    (hf_supp : ∀ x, x ∉ Set.Icc tMin b → f x = 0)
    (hF_pos : ∀ x ∈ Set.Ioc tMin b, 0 < F x ∧ F x ≤ 1) :
    Tendsto (fun N : ℕ ↦ expectedErasureTimeIntegral N F f) atTop (nhds tMin) := by
  refine (tendsto_intervalIntegral_minOrderStatPDF_mul_atTop
    htb hF0 hF1 hF_cont hderiv hf_cont hF_pos).congr fun N ↦ ?_
  change _ = ∫ x : ℝ, minOrderStatPDF N F f x * x
  rw [intervalIntegral.integral_of_le htb, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x ↦ minOrderStatPDF N F f x * x)
    fun x hx ↦ by simp [minOrderStatPDF_def, hf_supp x hx]

theorem tendsto_expectedErasureTimeIntegral_uniform_witness :
    Tendsto (fun N : ℕ ↦ expectedErasureTimeIntegral N (fun x ↦ x - 1)
      (fun x ↦ if x ∈ Set.Icc (1 : ℝ) 2 then (1 : ℝ) else 0)) atTop (nhds 1) := by
  refine tendsto_expectedErasureTimeIntegral_atTop (tMin := 1) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) (continuousOn_id.sub continuousOn_const) ?_ ?_ (fun x hx ↦ by simp [hx])
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; simp only [Set.Ioo_subset_Icc_self hx, ↓reduceIte]
    exact (hasDerivAt_id x).sub_const 1
  · exact (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ by simp [hx]

/-- Discrete $N \to \infty$ limit: $\mathbb{E}[\min_{i \le N} t_i] \to t_{\min}$. -/
theorem tendsto_integral_blockErasureTime_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ → Ω → ℕ} {tMin B : ℕ}
    (hindep : ∀ N : ℕ, iIndepFun (fun i : Fin (N + 1) ↦ t i) P)
    (hid : ∀ i : ℕ, IdentDistrib (t i) (t 0) P P) (hbound : ∀ i ω, t i ω ≤ B)
    (hmin_zero : P.real {ω | t 0 ω < tMin} = 0) (hmin_pos : 0 < P.real {ω | t 0 ω ≤ tMin}) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (blockErasureTime (fun i : Fin (N + 1) ↦ t i ω) : ℝ) ∂P)
      atTop (nhds (tMin : ℝ)) := by
  let p : ℝ := P.real {ω | t 0 ω ≤ tMin}
  have hp_pos : 0 < p := hmin_pos; have hp_le : p ≤ 1 := by simp [p]
  have h1p : Tendsto (fun N : ℕ ↦ (tMin : ℝ) + (B : ℝ) * (1 - p) ^ (N + 1))
      atTop (nhds (tMin : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - p) (by linarith) (by linarith)).comp
        (tendsto_add_atTop_nat 1)))
  have hT_int : ∀ N : ℕ, Integrable
      (fun ω ↦ (blockErasureTime (fun i : Fin (N + 1) ↦ t i ω) : ℝ)) P := fun N ↦
    Integrable.of_bound ((measurable_from_top.comp (TauCeti.measurable_orderStatistic
      0)).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
        (hid i).aemeasurable_fst)).aestronglyMeasurable (B : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr ((blockErasureTime_le _ 0).trans (hbound 0 ω)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1p (fun N ↦ ?_) (fun N ↦ ?_)
  · have h_all : ∀ᵐ ω ∂P, ∀ i : Fin (N + 1), tMin ≤ t i ω := ae_all_iff.mpr fun i ↦ by
      rw [ae_iff, show {ω | ¬ (tMin ≤ t i ω)} = t i ⁻¹' Set.Iio tMin by ext ω; simp [not_le],
        (hid i).measure_mem_eq measurableSet_Iio]; exact (measureReal_eq_zero_iff).mp hmin_zero
    simpa using integral_mono_ae (integrable_const (tMin : ℝ)) (hT_int N)
      (h_all.mono fun _ hω ↦ Nat.cast_le.mpr ((le_blockErasureTime_iff _ tMin).mpr hω))
  · let T : Ω → ℕ := fun ω ↦ blockErasureTime (fun i : Fin (N + 1) ↦ t i ω)
    let E : Set Ω := {ω | tMin < T ω}
    have hE_eq : E = ⋂ i : Fin (N + 1), (t i) ⁻¹' Set.Ioi tMin := by
      ext ω; simp only [E, T, blockErasureTime_eq_inf', Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ioi, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left]
    have hEn : NullMeasurableSet E P := hE_eq ▸
      NullMeasurableSet.iInter fun i ↦ (hid i).aemeasurable_fst.nullMeasurable measurableSet_Ioi
    have hEi : Integrable (E.indicator (fun _ ↦ (B : ℝ))) P :=
      Integrable.of_bound ((aestronglyMeasurable_const (b := (B : ℝ))).indicator₀ hEn) (B : ℝ)
        (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])
    have h0 : P (t 0 ⁻¹' Set.Ioi tMin) = ENNReal.ofReal (1 - p) := by
      have hn0 : NullMeasurableSet {ω | t 0 ω ≤ tMin} P :=
        (hid 0).aemeasurable_fst.nullMeasurable measurableSet_Iic
      rw [← show P.real (t 0 ⁻¹' Set.Ioi tMin) = 1 - p by
            rw [show t 0 ⁻¹' Set.Ioi tMin = {ω | t 0 ω ≤ tMin}ᶜ by ext ω; simp [not_le],
              measureReal_compl₀ hn0, probReal_univ],
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hPE : P.real E = (1 - p) ^ (N + 1) := by
      have hm : P E = ∏ _i : Fin (N + 1), ENNReal.ofReal (1 - p) := by
        rw [hE_eq, (hindep N).meas_iInter fun i ↦ ⟨Set.Ioi tMin, measurableSet_Ioi, rfl⟩]
        exact Finset.prod_congr rfl fun i _ ↦ ((hid i).measure_mem_eq measurableSet_Ioi).trans h0
      simp only [measureReal_def, hm, Finset.prod_const, Finset.card_fin]
      rw [← ENNReal.ofReal_pow (by linarith), ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
    refine (integral_mono (f := fun ω ↦ (T ω : ℝ))
      (g := fun ω ↦ (tMin : ℝ) + E.indicator (fun _ ↦ (B : ℝ)) ω) (hT_int N)
      ((integrable_const (tMin : ℝ)).add hEi) fun ω ↦ ?_).trans_eq ?_
    · by_cases hω : ω ∈ E
      · have hle : (T ω : ℝ) ≤ B := Nat.cast_le.mpr ((blockErasureTime_le _ 0).trans (hbound 0 ω))
        simp only [Set.indicator_of_mem hω]; linarith [show (0 : ℝ) ≤ tMin from Nat.cast_nonneg _]
      · simp only [Set.indicator_of_notMem hω, add_zero]; exact Nat.cast_le.mpr (not_lt.mp hω)
    · rw [integral_add (integrable_const _) hEi, integral_const, probReal_univ, smul_eq_mul,
        one_mul, integral_indicator₀ hEn, setIntegral_const, smul_eq_mul, mul_comm _ (B : ℝ), hPE]

/-- Non-vacuity witness for `tendsto_integral_blockErasureTime_atTop` on an i.i.d. Bernoulli(1/2)
product space with non-degenerate thresholds $t_{\min} = 1 < B = 2$. -/
theorem tendsto_integral_blockErasureTime_bernoulli_witness :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
    let t : ℕ → (ℕ → Bool) → ℕ := fun i ω ↦ if ω i then 1 else 2
    Tendsto (fun N : ℕ ↦ ∫ ω, (blockErasureTime (fun i : Fin (N + 1) ↦ t i ω) : ℝ) ∂P)
      atTop (nhds (1 : ℝ)) := by
  intro μ P t
  let g : Bool → ℕ := fun b ↦ if b then 1 else 2
  have hg : Measurable g := measurable_of_countable g
  have hindep_nat : iIndepFun (fun i (ω : ℕ → Bool) ↦ g (ω i)) P :=
    iIndepFun_infinitePi fun _ ↦ hg
  have hindep : ∀ N : ℕ, iIndepFun (fun i : Fin (N + 1) ↦ t i) P := fun N ↦
    hindep_nat.precomp Fin.val_injective
  have hid : ∀ i : ℕ, IdentDistrib (t i) (t 0) P P := fun i ↦
    IdentDistrib.comp (u := g)
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) i).trans
          (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) 0).symm⟩ hg
  have hbound : ∀ i ω, t i ω ≤ 2 := fun i ω ↦ by dsimp only [t]; split_ifs <;> omega
  have hmin_zero : P.real {ω | t 0 ω < 1} = 0 := by
    have hempty : {ω : ℕ → Bool | t 0 ω < 1} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, t]
      split_ifs <;> omega
    rw [hempty, measureReal_empty]
  have hmin_pos : 0 < P.real {ω | t 0 ω ≤ 1} := by
    have hset : {ω : ℕ → Bool | t 0 ω ≤ 1} =
        (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool) := by
      ext ω; cases h : ω 0 <;> simp [t, h]
    have hmeas : P.real ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool)) = μ.real {true} := by
      rw [measureReal_def, measureReal_def,
        ← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) 0,
        Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true)]
    rw [hset, hmeas, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)]
    norm_num
  simpa using tendsto_integral_blockErasureTime_atTop (tMin := 1) (B := 2) hindep hid hbound
    hmin_zero hmin_pos

/-! ### Section II-C: Storage Efficiency Upper Bounds and Decodability Cell-Count Bounds -/

theorem cellL1Norm_le_mul_pred_of_isWithinCapacity {n q : ℕ} {s : CellState n}
    (hs : IsWithinCapacity q s) : cellL1Norm s ≤ n * (q - 1) := by
  change (∑ i : Fin n, s i) ≤ n * (q - 1)
  exact (Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hs i)).trans_eq (by simp)

theorem le_cellMaxCharge_of_mul_pred_lt_cellL1Norm {n q : ℕ}
    {s : CellState n} (h : n * (q - 1) < cellL1Norm s) : q ≤ cellMaxCharge s := by
  by_contra hlt; push Not at hlt; exact absurd (cellL1Norm_le_mul_pred_of_isWithinCapacity
    fun i ↦ lt_of_le_of_lt (le_cellMaxCharge s i) hlt) (not_le.mpr h)

private theorem step_le_cellL1Norm {n : ℕ} (traj : ℕ → CellState n)
    (hstep : ∀ t, cellL1Norm (traj t) + 1 ≤ cellL1Norm (traj (t + 1))) (t : ℕ) :
    t ≤ cellL1Norm (traj t) :=
  Nat.rec (Nat.zero_le _) (fun k ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep k))) t

theorem exists_le_cellMaxCharge_of_step_l1Norm {n q : ℕ} (traj : ℕ → CellState n)
    (hstep : ∀ t, cellL1Norm (traj t) + 1 ≤ cellL1Norm (traj (t + 1))) :
    ∃ t, q ≤ cellMaxCharge (traj t) :=
  ⟨n * (q - 1) + 1, le_cellMaxCharge_of_mul_pred_lt_cellL1Norm
    (lt_of_lt_of_le (Nat.lt_succ_self _) (step_le_cellL1Norm traj hstep (n * (q - 1) + 1)))⟩

theorem cellStoppingTime_le_succ_mul_pred {n q : ℕ} (traj : ℕ → CellState n)
    (hstep : ∀ t, cellL1Norm (traj t) + 1 ≤ cellL1Norm (traj (t + 1))) :
    cellStoppingTime q traj (exists_le_cellMaxCharge_of_step_l1Norm traj hstep) ≤ n * (q - 1) + 1 :=
  Nat.find_min' _ (le_cellMaxCharge_of_mul_pred_lt_cellL1Norm
    (lt_of_lt_of_le (Nat.lt_succ_self _) (step_le_cellL1Norm traj hstep (n * (q - 1) + 1))))

theorem storageEfficiency_le_infoPerWrite {n q : ℕ} {expectedRewrites infoPerWrite : ℝ}
    (hn : 0 < n) (hq : 1 < q) (hR : expectedRewrites ≤ (n : ℝ) * ((q : ℝ) - 1))
    (hI : 0 ≤ infoPerWrite) :
    storageEfficiency n q expectedRewrites infoPerWrite ≤ infoPerWrite := by
  rw [storageEfficiency_def, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn)
    (sub_pos.mpr (Nat.one_lt_cast.mpr hq)))]; nlinarith

/-- Equation (6) (`eq:storage_efficiency_bound2`): $\gamma \le \log_2(kl)$. -/
theorem storageEfficiency_le_logb_mul {n q k l : ℕ} {expectedRewrites infoPerWrite : ℝ}
    (hn : 0 < n) (hq : 1 < q) (hR : expectedRewrites ≤ (n : ℝ) * ((q : ℝ) - 1))
    (hI_nonneg : 0 ≤ infoPerWrite) (hI : infoPerWrite ≤ Real.logb 2 ((k : ℝ) * (l : ℝ))) :
    storageEfficiency n q expectedRewrites infoPerWrite ≤ Real.logb 2 ((k : ℝ) * (l : ℝ)) :=
  (storageEfficiency_le_infoPerWrite hn hq hR hI_nonneg).trans hI

/-- Equation (7) (`eq:storage_efficiency_bound`): $\gamma \le k \log_2 l$. -/
theorem storageEfficiency_le_mul_logb {n q k l : ℕ} {expectedRewrites infoPerWrite : ℝ}
    (hn : 0 < n) (hq : 1 < q) (hR : expectedRewrites ≤ (n : ℝ) * ((q : ℝ) - 1))
    (hI_nonneg : 0 ≤ infoPerWrite) (hI : infoPerWrite ≤ (k : ℝ) * Real.logb 2 (l : ℝ)) :
    storageEfficiency n q expectedRewrites infoPerWrite ≤ (k : ℝ) * Real.logb 2 (l : ℝ) :=
  (storageEfficiency_le_infoPerWrite hn hq hR hI_nonneg).trans hI

/-- Stopping-time instantiation of `generalStorageEfficiency_le_mul_logb`: for any monotone
cell-state trajectory advancing by at least one charge unit per write and variable per-rewrite
information $I(\omega, i) \le k \log_2 l$, $\gamma \le k \log_2 l$. -/
theorem generalStorageEfficiency_cellStoppingTime_le_mul_logb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n q k l : ℕ}
    (hn : 0 < n) (hq : 1 < q) (hl : 1 ≤ l)
    (traj : Ω → ℕ → CellState n)
    (hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1)))
    (I : Ω → ℕ → ℝ)
    (hI : ∀ ω i, i < cellStoppingTime q (traj ω)
        (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 →
      I ω i ≤ (k : ℝ) * Real.logb 2 (l : ℝ)) :
    generalStorageEfficiency μ n q
      (fun ω ↦ cellStoppingTime q (traj ω)
        (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1) I ≤
      (k : ℝ) * Real.logb 2 (l : ℝ) :=
  generalStorageEfficiency_le_mul_logb μ hn hq hl _ I hI fun ω ↦ by
    have := cellStoppingTime_le_succ_mul_pred (q := q) (traj ω) (hstep ω); omega

/-! ### Information-Theoretic Entropy Bounds and Achievability -/

/-- Base-2 Shannon entropy $H_2(\mu) = H(\mu) / \ln 2$ (in bits) of a finite probability law. -/
noncomputable def shannonEntropyBits {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : Measure X) : ℝ := InformationTheory.shannonEntropyReal μ / Real.log 2

theorem shannonEntropyBits_nonneg {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : 0 ≤ shannonEntropyBits μ :=
  div_nonneg (InformationTheory.shannonEntropyReal_nonneg μ) (Real.log_nonneg (by norm_num))

theorem shannonEntropyBits_le_logb_card {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropyBits μ ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  unfold shannonEntropyBits; rw [Real.logb]; exact div_le_div_of_nonneg_right
    (InformationTheory.shannonEntropyReal_le_log_card μ) (Real.log_nonneg (by norm_num))

theorem shannonEntropyBits_uniform_eq {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    shannonEntropyBits (PMF.uniformFintype X).toMeasure = Real.logb 2 (Fintype.card X : ℝ) := by
  unfold shannonEntropyBits; rw [Real.logb, InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl]

theorem shannonEntropyBits_le_logb_mul_of_support {k l : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Finset α) (hsupp : μ (S : Set α)ᶜ = 0) (hS : S.card ≤ k * l) :
    shannonEntropyBits μ ≤ Real.logb 2 ((k : ℝ) * (l : ℝ)) := by
  classical
  have hzero : ∀ x ∉ S, μ {x} = 0 := fun x hx ↦
    measure_mono_null (Set.singleton_subset_iff.mpr hx) hsupp
  have hsum_S : ∑ x : S, μ {x.1} = 1 := by
    have hm := measure_biUnion_finset (μ := μ) (s := Finset.univ) (f := fun x ↦ ({x} : Set α))
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) fun a _ ↦ measurableSet_singleton a
    rw [show (⋃ x ∈ (Finset.univ : Finset α), ({x} : Set α)) = Set.univ by ext y; simp,
      measure_univ] at hm
    exact (Finset.sum_coe_sort S fun x ↦ μ {x}).trans
      ((Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hzero x hx).trans hm.symm)
  let p : PMF S := PMF.ofFintype (fun x : S ↦ μ {x.1}) hsum_S
  have hS_pos : 0 < S.card := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0] at hsum_S; simp at hsum_S
  unfold shannonEntropyBits; rw [Real.logb]
  refine div_le_div_of_nonneg_right ((le_trans (le_of_eq ?_)
    (InformationTheory.pmfShannonEntropyReal_le_log_card p)).trans ?_)
    (Real.log_nonneg (by norm_num))
  · rw [InformationTheory.shannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      show ∑ x : S, Real.negMulLog (p x).toReal = ∑ x ∈ S, Real.negMulLog (μ.real {x}) by
        simpa [p, Measure.real] using Finset.sum_coe_sort S fun x ↦ Real.negMulLog (μ.real {x})]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      simp [Measure.real, hzero x hx]).symm
  · rw [Fintype.card_coe]; exact Real.log_le_log (Nat.cast_pos.mpr hS_pos) (by exact_mod_cast hS)

private theorem integral_cellStoppingTime_pred_le {n q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hq : 1 < q) (traj : Ω → ℕ → CellState n)
    (hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1))) :
    (∫ ω, ((cellStoppingTime q (traj ω)
      (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 : ℕ) : ℝ) ∂P) ≤
      (n : ℝ) * ((q : ℝ) - 1) := by
  by_cases hint : Integrable (fun ω ↦ ((cellStoppingTime q (traj ω)
      (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 : ℕ) : ℝ)) P
  · simpa using integral_mono hint (integrable_const ((n : ℝ) * ((q : ℝ) - 1))) fun ω ↦ by
      have hle : cellStoppingTime q (traj ω)
          (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 ≤ n * (q - 1) := by
        have := cellStoppingTime_le_succ_mul_pred (q := q) (traj ω) (hstep ω); omega
      rw [← show ((n * (q - 1) : ℕ) : ℝ) = (n : ℝ) * ((q : ℝ) - 1) by
        rw [Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one]]; exact Nat.cast_le.mpr hle
  · rw [integral_undef hint]; exact mul_nonneg (Nat.cast_nonneg _)
      (by have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq.le; linarith)

/-- Information-theoretic bound, Equation (7) (`eq:storage_efficiency_bound`):
$\gamma \le k \log_2 l$. -/
theorem storageEfficiency_le_mul_logb_of_entropy {n k l q : ℕ} [NeZero l]
    [MeasurableSpace (Fin k → ZMod l)] [MeasurableSingletonClass (Fin k → ZMod l)]
    (μ : Measure (Fin k → ZMod l)) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hn : 0 < n) (hq : 1 < q) (traj : Ω → ℕ → CellState n)
    (hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1))) :
    storageEfficiency n q
      (∫ ω, ((cellStoppingTime q (traj ω)
        (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 : ℕ) : ℝ) ∂P)
      (shannonEntropyBits μ) ≤ (k : ℝ) * Real.logb 2 (l : ℝ) :=
  storageEfficiency_le_mul_logb hn hq
    (integral_cellStoppingTime_pred_le P hq traj hstep) (shannonEntropyBits_nonneg μ)
    (by have hcard : (Fintype.card (Fin k → ZMod l) : ℝ) = (l : ℝ) ^ k := by simp [ZMod.card]
        simpa [hcard, logb_two_natPow] using shannonEntropyBits_le_logb_card μ)

/-- Non-vacuity witness for `storageEfficiency_le_mul_logb_of_entropy` at
$l = 2, k = 2, n = 4, q = 4$. -/
theorem storageEfficiency_le_mul_logb_of_entropy_witness :
    let m : MeasurableSpace (Fin 2 → ZMod 2) := ⊤
    let μ : Measure (Fin 2 → ZMod 2) := (PMF.uniformFintype (Fin 2 → ZMod 2)).toMeasure
    let P : Measure Unit := Measure.dirac ()
    let traj : Unit → ℕ → CellState 4 :=
      fun _ t ↦ Nat.rec (zeroCellState 4)
        (fun r s ↦ incrCell s ⟨r % 4, Nat.mod_lt r (by decide)⟩) t
    ∃ hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1)),
      storageEfficiency 4 4
        (∫ ω, ((cellStoppingTime 4 (traj ω)
          (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 : ℕ) : ℝ) ∂P)
        (shannonEntropyBits μ) ≤ (2 : ℝ) * Real.logb 2 (2 : ℝ) ∧
      shannonEntropyBits μ = 2 := by
  intro m μ P traj
  have hsing : MeasurableSingletonClass (Fin 2 → ZMod 2) := ⟨fun _ ↦ trivial⟩
  have hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1)) := fun _ t ↦ by
    dsimp only [traj]
    rw [cellL1Norm_incrCell]
  refine ⟨hstep, storageEfficiency_le_mul_logb_of_entropy μ P (by omega) (by omega) traj hstep, ?_⟩
  rw [shannonEntropyBits_uniform_eq]
  have hcard : (Fintype.card (Fin 2 → ZMod 2) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
    simp [ZMod.card]; norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Information-theoretic bound, Equation (6) (`eq:storage_efficiency_bound2`):
$\gamma \le \log_2(kl)$. -/
theorem storageEfficiency_le_logb_mul_of_entropy {n q k l : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Finset α) (hsupp : μ (S : Set α)ᶜ = 0) (hS : S.card ≤ k * l)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hn : 0 < n) (hq : 1 < q) (traj : Ω → ℕ → CellState n)
    (hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1))) :
    storageEfficiency n q
      (∫ ω, ((cellStoppingTime q (traj ω)
        (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 : ℕ) : ℝ) ∂P)
      (shannonEntropyBits μ) ≤ Real.logb 2 ((k : ℝ) * (l : ℝ)) :=
  storageEfficiency_le_logb_mul hn hq (integral_cellStoppingTime_pred_le P hq traj hstep)
    (shannonEntropyBits_nonneg μ) (shannonEntropyBits_le_logb_mul_of_support μ S hsupp hS)

/-! ### Vector-Scalar Alphabet Equivalence and Single-Cell Increment Decodability -/

/-- Base-$l$ equivalence $\mathbb{Z}_l^k \simeq \mathbb{Z}_{l^k}$ (Section II-A). -/
def vectorEquivZMod (l k : ℕ) [NeZero l] : (Fin k → ZMod l) ≃ ZMod (l ^ k) :=
  (Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv l).symm).trans
    (finFunctionFinEquiv.trans (ZMod.finEquiv (l ^ k)).toEquiv)

/-- Subset decodability bound for single-cell unit increments: `S.card ≤ n + 1`. -/
theorem card_subset_le_succ_of_singleCellIncrement {n : ℕ} {α : Type*}
    (S : Finset α) {f : CellState n → α → CellState n} {g : CellState n → α}
    (s : CellState n) (hdec : ∀ x ∈ S, g (f s x) = x)
    (hinc : ∀ x ∈ S, f s x = s ∨ ∃ i : Fin n, f s x = incrCell s i) : S.card ≤ n + 1 := by
  classical
  let cands : Finset (CellState n) := insert s (Finset.univ.image fun i : Fin n ↦ incrCell s i)
  have hsub : S.image (f s) ⊆ cands := fun s' hs' ↦ by
    rcases Finset.mem_image.mp hs' with ⟨x, hx, rfl⟩
    rcases hinc x hx with h0 | ⟨i, hi⟩
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
  have hinj : Set.InjOn (f s) (S : Set α) := fun x hx y hy hxy ↦ by
    have := congrArg g hxy; rwa [hdec x hx, hdec y hy] at this
  exact (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)))

theorem card_alphabet_le_succ_of_singleCellIncrement {n : ℕ} {α : Type*} [Fintype α]
    {f : CellState n → α → CellState n} {g : CellState n → α} (hfg : IsValidModulationCode f g)
    (s : CellState n) (hinc : IsSingleCellIncrementAt f s) : Fintype.card α ≤ n + 1 := by
  rw [← Finset.card_univ]; exact card_subset_le_succ_of_singleCellIncrement Finset.univ s
    (fun x _ ↦ hfg.decode_encode s x) (fun x _ ↦ hinc x)

theorem le_numCells_of_singleCellIncrement_arbitrary {n l k : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = l ^ k) {f : CellState n → α → CellState n} {g : CellState n → α}
    (hfg : IsValidModulationCode f g) (s : CellState n) (hinc : IsSingleCellIncrementAt f s) :
    l ^ k - 1 ≤ n := by have := card_alphabet_le_succ_of_singleCellIncrement hfg s hinc; omega

theorem le_numCells_of_singleCellIncrement_singleVar {n k l : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = k * l) {f : CellState n → α → CellState n} {g : CellState n → α}
    (hfg : IsValidModulationCode f g) (s : CellState n) (hinc : IsSingleCellIncrementAt f s) :
    k * l - 1 ≤ n := by have := card_alphabet_le_succ_of_singleCellIncrement hfg s hinc; omega

theorem le_numCells_of_singleCellIncrement_subset {n k l : ℕ} {α : Type*}
    (S : Finset α) (hcard : S.card = k * l) {f : CellState n → α → CellState n}
    {g : CellState n → α} (s : CellState n) (hdec : ∀ x ∈ S, g (f s x) = x)
    (hinc : ∀ x ∈ S, f s x = s ∨ ∃ i : Fin n, f s x = incrCell s i) :
    k * l - 1 ≤ n := by have := card_subset_le_succ_of_singleCellIncrement S s hdec hinc; omega

/-- Exact cardinality $1 + k(l - 1)$ of the radius-$1$ Hamming ball around `x₀` in
$\mathbb{Z}_l^k$. -/
theorem card_hammingBallOne_eq {k l : ℕ} [NeZero l] (x₀ : Fin k → ZMod l) :
    (Finset.univ.filter fun x : Fin k → ZMod l ↦
      (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1).card = 1 + k * (l - 1) := by
  classical
  let S : Finset (Fin k → ZMod l) := Finset.univ.filter fun x ↦
    (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1
  have hS_eq : Finset.univ.filter (fun x : Fin k → ZMod l ↦
      (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1) = S := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  let ι := Unit ⊕ (Fin k × {z : ZMod l // z ≠ 0})
  let φ : ι → (Fin k → ZMod l) :=
    Sum.elim (fun _ ↦ x₀) (fun p ↦ Function.update x₀ p.1 (x₀ p.1 + p.2.1))
  have hmem : ∀ u : ι, φ u ∈ S := fun u ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases u with _ | ⟨i, ⟨z, _⟩⟩
    · simp [φ]
    · refine (Finset.card_le_card (t := {i}) fun j hj ↦ Finset.mem_singleton.mpr ?_).trans
        (by simp)
      by_contra hji; have hne := (Finset.mem_filter.mp hj).2
      simp [φ, Function.update_of_ne hji] at hne⟩
  have hinj : Function.Injective φ := fun u₁ u₂ h ↦ by
    rcases u₁ with _ | ⟨i₁, ⟨z₁, hz₁⟩⟩ <;> rcases u₂ with _ | ⟨i₂, ⟨z₂, hz₂⟩⟩
    · rfl
    · exact absurd (by simpa [φ] using (congr_fun h i₂).symm) hz₂
    · exact absurd (by simpa [φ] using congr_fun h i₁) hz₁
    · have hi : i₁ = i₂ := by by_contra hne; exact hz₁ (by
        simpa [φ, Function.update_of_ne hne] using congr_fun h i₁)
      subst hi; have hv := congr_fun h i₁
      simp only [φ, Sum.elim_inr, Function.update_self] at hv
      have hz := add_left_cancel hv; subst hz; rfl
  have hsurj : ∀ x ∈ S, ∃ u : ι, φ u = x := fun x hx ↦ by
    have hcard := (Finset.mem_filter.mp hx).2
    let D := Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · refine ⟨Sum.inl (), ?_⟩
      ext i; by_contra hne
      simp only [φ, Sum.elim_inl] at hne
      have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
      have hD0 : D = ∅ := Finset.card_eq_zero.mp h0
      rw [hD0] at hi; simp at hi
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hmem_i : i ∈ D := by
        change i ∈ Finset.univ.filter fun j : Fin k ↦ x j ≠ x₀ j
        rw [hi]; exact Finset.mem_singleton_self i
      have hxi : x i ≠ x₀ i := (Finset.mem_filter.mp hmem_i).2
      refine ⟨Sum.inr ⟨i, ⟨x i - x₀ i, sub_ne_zero.mpr hxi⟩⟩, ?_⟩
      ext j; by_cases hji : j = i
      · subst hji; simp [φ]
      · simp only [φ, Sum.elim_inr, Function.update_of_ne hji]
        by_contra hne
        have hj : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
        have hDi : D = {i} := hi
        rw [hDi, Finset.mem_singleton] at hj; exact hji hj
  have hbij : S.card = Fintype.card ι := by
    rw [← Finset.card_univ]
    exact (Finset.card_bij (fun u _ ↦ φ u) (fun u _ ↦ hmem u)
      (fun u₁ _ u₂ _ h ↦ hinj h) fun x hx ↦
        let ⟨u, hu⟩ := hsurj x hx; ⟨u, Finset.mem_univ u, hu⟩).symm
  have h1 : Fintype.card ι = 1 + k * (l - 1) := by
    simp only [ι, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_subtype_compl (fun z : ZMod l ↦ z = 0), ZMod.card, Fintype.card_unique]
  rw [hS_eq, hbij, h1]

/-- For $1 \le k$ and $1 \le l$, the radius-$1$ Hamming ball has size $1 + k(l - 1) \le k l$. -/
theorem card_hammingBallOne_le_mul {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) [NeZero l]
    (x₀ : Fin k → ZMod l) :
    (Finset.univ.filter fun x : Fin k → ZMod l ↦
      (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1).card ≤ k * l := by
  rw [card_hammingBallOne_eq x₀]
  have hmul : 1 + k * (l - 1) + k = 1 + k * l := by
    calc 1 + k * (l - 1) + k = 1 + k * (l - 1 + 1) := by ring
      _ = 1 + k * l := by rw [Nat.sub_add_cancel hl]
  omega

/-- Non-vacuity witness for `storageEfficiency_le_logb_mul_of_entropy` at
$k = 2, l = 2, n = 2, q = 4$ with the uniform law on the $3$-element radius-$1$ Hamming ball
around $0$ in $\mathbb{Z}_2^2$. -/
theorem storageEfficiency_le_logb_mul_of_entropy_witness :
    let m : MeasurableSpace (Fin 2 → ZMod 2) := ⊤
    let S : Finset (Fin 2 → ZMod 2) := Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦
      (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0).card ≤ 1
    let hne : Nonempty S :=
      ⟨⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 2 → ZMod 2), by simp⟩⟩⟩
    let μ : Measure (Fin 2 → ZMod 2) :=
      ((PMF.uniformFintype S).map (Subtype.val : S → Fin 2 → ZMod 2)).toMeasure
    let P : Measure Unit := Measure.dirac ()
    let traj : Unit → ℕ → CellState 2 :=
      fun _ t ↦ Nat.rec (zeroCellState 2)
        (fun r s ↦ incrCell s ⟨r % 2, Nat.mod_lt r (by decide)⟩) t
    ∃ hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1)),
      storageEfficiency 2 4
        (∫ ω, ((cellStoppingTime 4 (traj ω)
          (exists_le_cellMaxCharge_of_step_l1Norm (traj ω) (hstep ω)) - 1 : ℕ) : ℝ) ∂P)
        (shannonEntropyBits μ) ≤ Real.logb 2 ((2 : ℝ) * (2 : ℝ)) ∧
      shannonEntropyBits μ = Real.logb 2 3 := by
  intro m S hne μ P traj
  have hsing : MeasurableSingletonClass (Fin 2 → ZMod 2) := ⟨fun _ ↦ trivial⟩
  have hstep : ∀ ω t, cellL1Norm (traj ω t) + 1 ≤ cellL1Norm (traj ω (t + 1)) := fun _ t ↦ by
    dsimp only [traj]
    rw [cellL1Norm_incrCell]
  have hsupp : μ (S : Set (Fin 2 → ZMod 2))ᶜ = 0 := by
    let p : PMF (Fin 2 → ZMod 2) := (PMF.uniformFintype S).map (Subtype.val : S → Fin 2 → ZMod 2)
    change p.toMeasure (S : Set (Fin 2 → ZMod 2))ᶜ = 0
    rw [p.toMeasure_apply_eq_zero_iff (show MeasurableSet (S : Set (Fin 2 → ZMod 2))ᶜ from trivial)]
    dsimp only [p]
    rw [PMF.support_map, PMF.support_uniformFintype, Set.disjoint_compl_right_iff_subset]
    rintro _ ⟨x, -, rfl⟩
    exact Finset.mem_coe.mpr x.2
  have hS : S.card ≤ 2 * 2 :=
    card_hammingBallOne_le_mul (by omega) (by omega) (fun _ : Fin 2 ↦ (0 : ZMod 2))
  refine ⟨hstep,
    storageEfficiency_le_logb_mul_of_entropy μ S hsupp hS P (by omega) (by omega) traj hstep, ?_⟩
  unfold shannonEntropyBits
  rw [Real.logb]
  dsimp only [μ]
  rw [InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype S)).mpr rfl]
  have hS3 : S.card = 3 := by
    have h : S.card = 1 + 2 * (2 - 1) := card_hammingBallOne_eq (fun _ : Fin 2 ↦ (0 : ZMod 2))
    omega
  rw [Fintype.card_coe, hS3, Nat.cast_ofNat]

/-- Radius-$1$ Hamming ball decodability bound on $\mathbb{Z}_l^k$: $n \ge k(l - 1)$. -/
theorem le_numCells_of_singleCellIncrement_singleCoord {n k l : ℕ} [NeZero l]
    (x₀ : Fin k → ZMod l) {f : CellState n → (Fin k → ZMod l) → CellState n}
    {g : CellState n → (Fin k → ZMod l)} (s : CellState n)
    (hdec : ∀ x ∈ Finset.univ.filter (fun x : Fin k → ZMod l ↦
        (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1), g (f s x) = x)
    (hinc : ∀ x ∈ Finset.univ.filter (fun x : Fin k → ZMod l ↦
        (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1),
      f s x = s ∨ ∃ i : Fin n, f s x = incrCell s i) : k * (l - 1) ≤ n := by
  let S : Finset (Fin k → ZMod l) := Finset.univ.filter fun x ↦
    (Finset.univ.filter fun i : Fin k ↦ x i ≠ x₀ i).card ≤ 1
  have h1 : S.card = 1 + k * (l - 1) := card_hammingBallOne_eq x₀
  have h2 : S.card ≤ n + 1 := card_subset_le_succ_of_singleCellIncrement S s hdec hinc
  omega

/-- Sharpness witness for `le_numCells_of_singleCellIncrement_singleCoord` at $k = 2, l = 2,
n = 2$: single-coordinate-change single-cell-increment decodability holds at every state $s$
around $x_0 = g(s)$ even though $n = 2 < kl - 1 = 3$ (matching $k(l - 1) = 2 \le n$). -/
theorem exists_singleCoord_code_two_lt_mul_pred :
    ∃ (f : CellState 2 → (Fin 2 → ZMod 2) → CellState 2) (g : CellState 2 → (Fin 2 → ZMod 2)),
      IsValidModulationCode f g ∧ (2 : ℕ) < 2 * 2 - 1 ∧
      ∀ s : CellState 2,
        (∀ x ∈ Finset.univ.filter (fun x : Fin 2 → ZMod 2 ↦
            (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ g s i).card ≤ 1),
          g (f s x) = x) ∧
        (∀ x ∈ Finset.univ.filter (fun x : Fin 2 → ZMod 2 ↦
            (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ g s i).card ≤ 1),
          f s x = s ∨ ∃ i : Fin 2, f s x = incrCell s i) := by
  let g : CellState 2 → (Fin 2 → ZMod 2) := fun s i ↦ (s i : ZMod 2)
  let f : CellState 2 → (Fin 2 → ZMod 2) → CellState 2 := fun s x ↦
    if x 0 ≠ g s 0 then
      if x 1 ≠ g s 1 then incrCell (incrCell s 0) 1 else incrCell s 0
    else
      if x 1 ≠ g s 1 then incrCell s 1 else s
  have hz2 : ∀ a b : ZMod 2, (if b ≠ a then a + 1 else a) = b := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdec : ∀ s x, g (f s x) = x := fun s x ↦ by
    ext i; dsimp only [f, g]
    split_ifs with h0 h1 h2 <;> fin_cases i
    · simpa [h0, h01] using hz2 (s 0) (x 0)
    · simpa [h1, h10] using hz2 (s 1) (x 1)
    · simpa [h0] using hz2 (s 0) (x 0)
    · simpa [h1, h10] using hz2 (s 1) (x 1)
    · simpa [h0, h01] using hz2 (s 0) (x 0)
    · simpa [h2] using hz2 (s 1) (x 1)
    · simpa [h0] using hz2 (s 0) (x 0)
    · simpa [h2] using hz2 (s 1) (x 1)
  have hmono : ∀ s x, s ≤ f s x := fun s x ↦ by
    dsimp only [f]; split_ifs
    exacts [(le_incrCell s 0).trans (le_incrCell _ 1), le_incrCell s 0, le_incrCell s 1, le_rfl]
  refine ⟨f, g, ⟨hdec, hmono⟩, by omega, fun s ↦ ⟨fun x _ ↦ hdec s x, fun x hx ↦ ?_⟩⟩
  have hcard := (Finset.mem_filter.mp hx).2
  have hnot : ¬ (x 0 ≠ g s 0 ∧ x 1 ≠ g s 1) := by
    rintro ⟨h0, h1⟩
    have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ g s i) = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [huniv, Finset.card_fin] at hcard; omega
  dsimp only [f]; split_ifs with h0 h1
  exacts [absurd ⟨h0, h1⟩ hnot, Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inl rfl]

/-! ### Section V: Loss Factor $\eta$ -/

/-- Exact relationship $\gamma = (1 - \eta) I_0$ between storage efficiency and loss factor. -/
theorem storageEfficiency_eq_one_sub_lossFactor_mul {n q : ℕ} (expectedRewrites infoPerWrite : ℝ) :
    storageEfficiency n q expectedRewrites infoPerWrite =
      (1 - lossFactor n q expectedRewrites) * infoPerWrite := by
  rw [storageEfficiency_def]
  change _ = (1 - (1 - expectedRewrites / ((n : ℝ) * ((q : ℝ) - 1)))) * infoPerWrite; ring

end Papers.arxiv_0910_2005
