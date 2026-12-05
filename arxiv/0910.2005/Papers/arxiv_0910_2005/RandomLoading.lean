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
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_0910_2005.SystemModel

/-!
# Section IV-A: Random Loading, Balls-into-Bins Bounds, and Storage Efficiency for Moderate $q$

Formalizes Section IV-A (*Analysis for Moderately Large $q$*, lines 460–610) of Fan Zhang and
Henry D. Pfister, *Modulation Codes for Flash Memory Based on Load-Balancing Theory*
(`arXiv:0910.2005v1`).

## Main definitions and results

* `BallsConfig m n`, `binLoad`, `maxBinLoad`, `uniformBallsProb`, `uniformBinMeasure`,
  `uniformBallsMeasure`, `uniformBallsProb_eq_measurePi`, `binLoadAtLeastEvent`,
  `allBinsBelowEvent`: finite probability model for placing $m$ balls independently and
  uniformly at random into $n$ bins, linked to Mathlib's product probability measure.
* `card_binLoadAtLeastEvent_le`, `uniformBallsProb_binLoadAtLeastEvent_le_choose`,
  `choose_le_mul_exp_div_pow`, `uniformBallsProb_binLoadAtLeastEvent_le` (Equation 8,
  `eq:maxload_ub`), `one_sub_mul_le_uniformBallsProb_allBinsBelowEvent`:
  subset union bound $\Pr\{E_k\} \le \binom{m}{k}(1/n)^k$, Stirling-type bound
  $\binom{m}{k} \le (me/k)^k$, single-bin tail bound $\Pr\{E_k\} \le (me/(nk))^k$, and
  multi-bin union bound $\Pr\{\tilde{E}_k\} \ge 1 - n(me/(nk))^k$.
* `maxLoadTailBound`, `maxLoadTailBound_mono_balls`, `maxLoadTailBound_anti`,
  `allBinsBelowEvent_succ_floor_eq`,
  `one_sub_mul_maxLoadTailBound_le_uniformBallsProb_maxBinLoad_le`,
  `theorem_random_loading_part1`, `theorem_random_loading_part2`,
  `theorem_random_loading_part2_inv`, `theorem_random_loading_part3`,
  `tendsto_theorem_random_loading_part1`, `tendsto_theorem_random_loading_part2`,
  `tendsto_theorem_random_loading_part3`, `theorem2_part3_log_ineq_false`,
  `theorem2_part3_union_bound_witness`:
  end-to-end probabilistic bounds, $1 - o(1)$ convergence corollaries, and Theorem 2(iii)
  proof-step counterexample witnesses for Theorem 2 (`thm:random_loading`) on `maxBinLoad ω`
  across all three ball-count regimes $m = d_1 n$, $m = n \ln n$, and $m = c_3 n^{d_2}$.
* `tendsto_log_log_div_log_atTop` (Remark 6): asymptotic vanishing
  $\lim_{n \to \infty} \frac{\ln \ln n}{\ln n} = 0$ of the usable charge fraction for fixed $q$.
* `raabStegerFunc`, `strictAntiOn_raabStegerFunc`, `existsUnique_raabStegerRoot`,
  `raabStegerRoot`, `raabStegerFunc_eq_zero_iff_lambertW`,
  `storageEfficiency_logRegime_eq`, `storageEfficiency_linearRegime_eq`,
  `tendsto_normStorageEfficiency_constQ_atTop` (Theorem 3, `thm:gamma1`, and Remark 7),
  together with explicit counterexample witnesses `linearRegime_threshold_ne_ballRatio` and
  `logRegime_theta_ne_one` documenting the parameter-symbol conflation in Theorem 3's statement.
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Balls-into-Bins Model and Equation (8) (`eq:maxload_ub`) -/

/-- Sample space of placing $m$ distinguishable balls into $n$ bins: each configuration
$\omega : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ records the bin chosen for each of the $m$ balls. -/
abbrev BallsConfig (m n : ℕ) : Type := Fin m → Fin n

/-- The load (number of balls) in bin $j \in \mathrm{Fin}\,n$ under configuration $\omega$. -/
def binLoad {m n : ℕ} (ω : BallsConfig m n) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ ω i = j)).card

theorem binLoad_def {m n : ℕ} (ω : BallsConfig m n) (j : Fin n) :
    binLoad ω j = (Finset.univ.filter (fun i : Fin m ↦ ω i = j)).card := rfl

/-- The maximum load $L = \max_{j \in \mathrm{Fin}\,n} \mathrm{binLoad}\,\omega\,j$ across all
$n$ bins. -/
def maxBinLoad {m n : ℕ} (ω : BallsConfig m n) : ℕ := Finset.univ.sup (binLoad ω)

/-- The loads across all $n$ bins sum to the total number of balls $m$. -/
theorem sum_binLoad_eq {m n : ℕ} (ω : BallsConfig m n) : ∑ j : Fin n, binLoad ω j = m := by
  unfold binLoad
  have h := (Finset.card_eq_sum_card_fiberwise
    (f := ω) (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n)))
    (fun i _ ↦ Finset.mem_univ (ω i))).symm
  simpa using h

theorem binLoad_le_maxBinLoad {m n : ℕ} (ω : BallsConfig m n) (j : Fin n) :
    binLoad ω j ≤ maxBinLoad ω :=
  Finset.le_sup (f := binLoad ω) (Finset.mem_univ j)

theorem binLoad_le_numBalls {m n : ℕ} (ω : BallsConfig m n) (j : Fin n) : binLoad ω j ≤ m := by
  unfold binLoad
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i ↦ ω i = j)

theorem maxBinLoad_le_iff {m n : ℕ} (ω : BallsConfig m n) (k : ℕ) :
    maxBinLoad ω ≤ k ↔ ∀ j : Fin n, binLoad ω j ≤ k :=
  Finset.sup_le_iff.trans ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

theorem maxBinLoad_lt_iff {m n : ℕ} (ω : BallsConfig m n) {k : ℕ} (hk : 0 < k) :
    maxBinLoad ω < k ↔ ∀ j : Fin n, binLoad ω j < k :=
  (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (Nat.ne_of_gt hk))).trans
    ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Uniform probability $\Pr\{A\} = |A| / n^m$ of an event $A \subseteq \mathrm{BallsConfig}\,m\,n$
when each of the $m$ balls is placed independently and uniformly into one of the $n$ bins. -/
noncomputable def uniformBallsProb {m n : ℕ} (A : Finset (BallsConfig m n)) : ℝ :=
  (A.card : ℝ) / ((n : ℝ) ^ m)

theorem uniformBallsProb_def {m n : ℕ} (A : Finset (BallsConfig m n)) :
    uniformBallsProb A = (A.card : ℝ) / ((n : ℝ) ^ m) := rfl

/-- Uniform probability measure on `Fin n` defined as `(n : ℝ≥0∞)⁻¹ • Measure.count`. -/
noncomputable def uniformBinMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))

theorem uniformBinMeasure_apply (n : ℕ) (s : Set (Fin n)) :
    uniformBinMeasure n s = (n : ℝ≥0∞)⁻¹ * Measure.count s := rfl

theorem isProbabilityMeasure_uniformBinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformBinMeasure n) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    simp [uniformBinMeasure, Measure.count_univ, ENNReal.inv_mul_cancel hn0 hntop]

/-- Canonical product probability measure on `BallsConfig m n = Fin m → Fin n` representing $m$
independent uniform draws from `Fin n`. -/
noncomputable def uniformBallsMeasure (m n : ℕ) : Measure (BallsConfig m n) :=
  Measure.pi fun _ : Fin m ↦ uniformBinMeasure n

theorem isProbabilityMeasure_uniformBallsMeasure (m n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformBallsMeasure m n) := by
  have : IsProbabilityMeasure (uniformBinMeasure n) := isProbabilityMeasure_uniformBinMeasure n
  unfold uniformBallsMeasure
  infer_instance

/-- `uniformBinMeasure n` equals the canonical uniform PMF measure
`(PMF.uniformFintype (Fin n)).toMeasure`. -/
@[simp] theorem uniformBinMeasure_eq_toMeasure_uniformFintype (n : ℕ) [NeZero n] :
    uniformBinMeasure n = (PMF.uniformFintype (Fin n)).toMeasure := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [uniformBinMeasure_apply, Measure.count_singleton, mul_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.uniformFintype_apply, Fintype.card_fin]

/-- `uniformBallsMeasure m n` equals the `m`-fold product measure of the canonical uniform PMF
measure `(PMF.uniformFintype (Fin n)).toMeasure`. -/
theorem uniformBallsMeasure_eq_pi_uniformFintype (m n : ℕ) [NeZero n] :
    uniformBallsMeasure m n =
      Measure.pi fun _ : Fin m ↦ (PMF.uniformFintype (Fin n)).toMeasure := by
  simp only [uniformBallsMeasure, uniformBinMeasure_eq_toMeasure_uniformFintype]

/-- Canonical probability bridge: for $n \ge 1$, the elementary ratio `uniformBallsProb A` agrees
with Mathlib's product probability measure `(Measure.pi fun _ ↦ (n : ℝ≥0∞)⁻¹ • Measure.count).real`
evaluated on `(A : Set (BallsConfig m n))`. -/
theorem uniformBallsProb_eq_measurePi {m n : ℕ} (hn : 1 ≤ n) (A : Finset (BallsConfig m n)) :
    uniformBallsProb A =
      (Measure.pi fun _ : Fin m ↦ ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n)))).real
        (A : Set (BallsConfig m n)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) :=
    isProbabilityMeasure_uniformBinMeasure n
  let μ : Measure (BallsConfig m n) :=
    Measure.pi fun _ : Fin m ↦ ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n)))
  have hsingle : ∀ ω : BallsConfig m n, μ {ω} = ((n : ℝ≥0∞) ^ m)⁻¹ := by
    intro ω
    have hset : ({ω} : Set (BallsConfig m n)) = Set.univ.pi fun i ↦ ({ω i} : Set (Fin n)) := by
      ext f
      simp [funext_iff]
    rw [hset, Measure.pi_pi]
    simp [ENNReal.inv_pow]
  have hmeas : μ (A : Set (BallsConfig m n)) = (A.card : ℝ≥0∞) * ((n : ℝ≥0∞) ^ m)⁻¹ := by
    have hbi : (A : Set (BallsConfig m n)) = ⋃ ω ∈ A, ({ω} : Set (BallsConfig m n)) := by
      ext ω; simp
    rw [hbi, measure_biUnion_finset]
    · simp [hsingle]
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro _ _; exact measurableSet_singleton _
  unfold uniformBallsProb
  change (A.card : ℝ) / (n : ℝ) ^ m = (μ (A : Set (BallsConfig m n))).toReal
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Canonical probability bridge expressing `uniformBallsProb A` via the `m`-fold product of the
canonical uniform PMF measure `(PMF.uniformFintype (Fin n)).toMeasure`. -/
theorem uniformBallsProb_eq_measurePi_uniformFintype {m n : ℕ} [NeZero n]
    (A : Finset (BallsConfig m n)) :
    uniformBallsProb A =
      (Measure.pi fun _ : Fin m ↦ (PMF.uniformFintype (Fin n)).toMeasure).real
        (A : Set (BallsConfig m n)) := by
  rw [uniformBallsProb_eq_measurePi (Nat.pos_of_ne_zero (NeZero.ne n)) A]
  have hbin : ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) =
      (PMF.uniformFintype (Fin n)).toMeasure :=
    uniformBinMeasure_eq_toMeasure_uniformFintype n
  simp only [hbin]

/-- The event $E_k(j) = \{\omega \mid k \le \mathrm{binLoad}\,\omega\,j\}$ that bin $j$ receives
at least $k$ balls (Section IV-A, proof of Theorem 2). -/
def binLoadAtLeastEvent (m n : ℕ) (j : Fin n) (k : ℕ) : Finset (BallsConfig m n) :=
  Finset.univ.filter (fun ω ↦ k ≤ binLoad ω j)

@[simp]
theorem mem_binLoadAtLeastEvent_iff {m n k : ℕ} {j : Fin n} {ω : BallsConfig m n} :
    ω ∈ binLoadAtLeastEvent m n j k ↔ k ≤ binLoad ω j := by
  simp [binLoadAtLeastEvent]

/-- The event $\tilde{E}_k = \{\omega \mid \forall j,\, \mathrm{binLoad}\,\omega\,j < k\}$ that all
$n$ bins have strictly fewer than $k$ balls (equivalently, at most $k - 1$ balls). -/
def allBinsBelowEvent (m n : ℕ) (k : ℕ) : Finset (BallsConfig m n) :=
  Finset.univ.filter (fun ω ↦ ∀ j : Fin n, binLoad ω j < k)

/-- The sub-event of configurations in which every ball in a fixed subset
$S \subseteq \mathrm{Fin}\,m$ is placed into bin $j$. -/
def subsetInBinEvent (m n : ℕ) (j : Fin n) (S : Finset (Fin m)) : Finset (BallsConfig m n) :=
  Finset.univ.filter (fun ω ↦ ∀ i ∈ S, ω i = j)

/-- The number of configurations in which every ball in $S \subseteq \mathrm{Fin}\,m$ lands in
bin $j$ is $n^{m - |S|}$. -/
theorem card_subsetInBinEvent (m n : ℕ) (j : Fin n) (S : Finset (Fin m)) :
    (subsetInBinEvent m n j S).card = n ^ (m - S.card) := by
  classical
  let extCfg : ((Sᶜ : Finset (Fin m)) → Fin n) → BallsConfig m n :=
    fun g i ↦ if hi : i ∈ Sᶜ then g ⟨i, hi⟩ else j
  have hinj : Function.Injective extCfg := by
    intro g₁ g₂ h; funext ⟨i, hi⟩; have hi_eq := congr_fun h i
    simp only [extCfg, hi, ↓reduceDIte] at hi_eq; exact hi_eq
  have himg : Finset.univ.image extCfg = subsetInBinEvent m n j S := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_univ, true_and, subsetInBinEvent, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩ i hiS
      have hiSc : i ∉ Sᶜ := by simp [hiS]
      simp only [extCfg, hiSc, ↓reduceDIte]
    · intro hω; refine ⟨fun x ↦ ω x.1, funext fun i ↦ ?_⟩
      by_cases hi : i ∈ Sᶜ
      · simp only [extCfg, hi, ↓reduceDIte]
      · have hiS : i ∈ S := by simpa using hi
        simp only [extCfg, hi, ↓reduceDIte, hω i hiS]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- Every configuration in which bin $j$ receives at least $k$ balls belongs to
`subsetInBinEvent m n j S` for some $k$-element subset $S \subseteq \mathrm{Fin}\,m$. -/
theorem binLoadAtLeastEvent_subset_biUnion (m n : ℕ) (j : Fin n) (k : ℕ) :
    binLoadAtLeastEvent m n j k ⊆
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))).biUnion (subsetInBinEvent m n j) := by
  intro ω hω; rw [binLoadAtLeastEvent, Finset.mem_filter] at hω
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hω.2
  rw [Finset.mem_biUnion]
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
  simp only [subsetInBinEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun i hiS ↦ (Finset.mem_filter.mp (hS_sub hiS)).2

/-- Combinatorial subset union bound: $|E_k(j)| \le \binom{m}{k} n^{m - k}$. -/
theorem card_binLoadAtLeastEvent_le (m n : ℕ) (j : Fin n) (k : ℕ) :
    (binLoadAtLeastEvent m n j k).card ≤ m.choose k * n ^ (m - k) := by
  calc (binLoadAtLeastEvent m n j k).card
      ≤ ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).biUnion
          (subsetInBinEvent m n j)).card :=
        Finset.card_le_card (binLoadAtLeastEvent_subset_biUnion m n j k)
    _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          (subsetInBinEvent m n j S).card := Finset.card_biUnion_le
    _ = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), n ^ (m - k) :=
        Finset.sum_congr rfl fun S hS ↦ by
          rw [card_subsetInBinEvent, (Finset.mem_powersetCard.mp hS).2]
    _ = m.choose k * n ^ (m - k) := by simp [Finset.card_powersetCard]

/-- Subset union bound from the proof of Theorem 2 (line 516):
$\Pr\{E_k\} \le \binom{m}{k} (1/n)^k$. -/
theorem uniformBallsProb_binLoadAtLeastEvent_le_choose (m n : ℕ) (j : Fin n) (k : ℕ) :
    uniformBallsProb (binLoadAtLeastEvent m n j k) ≤
      (m.choose k : ℝ) * (1 / (n : ℝ)) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  by_cases hkm : k ≤ m
  · unfold uniformBallsProb
    have hcard : ((binLoadAtLeastEvent m n j k).card : ℝ) ≤
        (m.choose k : ℝ) * (n : ℝ) ^ (m - k) := by
      exact_mod_cast card_binLoadAtLeastEvent_le m n j k
    have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - k) * (n : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    calc ((binLoadAtLeastEvent m n j k).card : ℝ) / (n : ℝ) ^ m
        ≤ ((m.choose k : ℝ) * (n : ℝ) ^ (m - k)) / ((n : ℝ) ^ (m - k) * (n : ℝ) ^ k) := by
          rw [← hpow]; exact div_le_div_of_nonneg_right hcard (pow_nonneg hn_pos.le m)
      _ = (m.choose k : ℝ) * (1 / (n : ℝ)) ^ k := by
          have hmk_ne : (n : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero _ hn_pos.ne'
          rw [one_div, inv_pow, mul_comm ((n : ℝ) ^ (m - k)) ((n : ℝ) ^ k),
            mul_div_mul_right _ _ hmk_ne, div_eq_mul_inv]
  · have hgt : m < k := Nat.lt_of_not_ge hkm
    have hempty : binLoadAtLeastEvent m n j k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro ω hω
      simp only [binLoadAtLeastEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact absurd (hω.trans (binLoad_le_numBalls ω j)) (not_le.mpr hgt)
    simp [uniformBallsProb, hempty, Nat.choose_eq_zero_of_lt hgt]

/-- Stirling-type upper bound $\binom{m}{k} \le (me/k)^k$ for $k \ge 1$ (Section IV-A, line 517),
proved from $\binom{m}{k} k! = m^{\underline{k}} \le m^k$ and $k^k / k! \le e^k$. -/
theorem choose_le_mul_exp_div_pow (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : m.choose k * k.factorial ≤ m ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m k
  have hdesc_real : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast hdesc
  have hexp_k : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by simp [← Real.exp_nat_mul]
    rwa [h2] at h1
  have hpow_le : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfact_pos).mp hexp_k
  have hmul : (m.choose k : ℝ) * (k : ℝ) ^ k ≤ ((m : ℝ) * Real.exp 1) ^ k := by
    calc (m.choose k : ℝ) * (k : ℝ) ^ k
        ≤ (m.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = ((m.choose k : ℝ) * (k.factorial : ℝ)) * (Real.exp 1) ^ k := by ring
      _ ≤ (m : ℝ) ^ k * (Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hdesc_real (pow_nonneg (Real.exp_pos 1).le k)
      _ = ((m : ℝ) * Real.exp 1) ^ k := (mul_pow (m : ℝ) (Real.exp 1) k).symm
  rw [div_pow]; exact (le_div_iff₀ (pow_pos hk_pos k)).mpr hmul

/-- Equation (8) (`eq:maxload_ub`, line 519): for any bin $j \in \mathrm{Fin}\,n$ and threshold
$k \ge 1$, $\Pr\{E_k(j)\} \le \bigl(\frac{m e}{n k}\bigr)^k$. -/
theorem uniformBallsProb_binLoadAtLeastEvent_le (m n : ℕ) (j : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    uniformBallsProb (binLoadAtLeastEvent m n j k) ≤
      ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k := by
  calc uniformBallsProb (binLoadAtLeastEvent m n j k)
      ≤ (m.choose k : ℝ) * (1 / (n : ℝ)) ^ k :=
        uniformBallsProb_binLoadAtLeastEvent_le_choose m n j k
    _ ≤ ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * (1 / (n : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (choose_le_mul_exp_div_pow m hk) (by positivity)
    _ = ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k := by rw [← mul_pow]; congr 1; ring

/-- Union bound across all $n$ bins: $n^m \le |\tilde{E}_k| + \sum_{j} |E_k(j)|$. -/
theorem card_univ_le_card_allBinsBelow_add_sum (m n k : ℕ) :
    n ^ m ≤ (allBinsBelowEvent m n k).card +
      ∑ j : Fin n, (binLoadAtLeastEvent m n j k).card := by
  classical
  have huniv : (Finset.univ : Finset (BallsConfig m n)) ⊆
      allBinsBelowEvent m n k ∪
        Finset.univ.biUnion (fun j : Fin n ↦ binLoadAtLeastEvent m n j k) := by
    intro ω _; rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases h : ∀ j : Fin n, binLoad ω j < k
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩)
    · push Not at h; obtain ⟨j, hj⟩ := h
      exact Or.inr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hj⟩⟩
  calc n ^ m = (Finset.univ : Finset (BallsConfig m n)).card := by simp
    _ ≤ (allBinsBelowEvent m n k ∪
          Finset.univ.biUnion (fun j : Fin n ↦ binLoadAtLeastEvent m n j k)).card :=
        Finset.card_le_card huniv
    _ ≤ (allBinsBelowEvent m n k).card +
          (Finset.univ.biUnion (fun j : Fin n ↦ binLoadAtLeastEvent m n j k)).card :=
        Finset.card_union_le _ _
    _ ≤ (allBinsBelowEvent m n k).card +
          ∑ j : Fin n, (binLoadAtLeastEvent m n j k).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

/-- Multi-bin union bound (lines 527–528): for $n \ge 1$ and $k \ge 1$,
$\Pr\{\tilde{E}_k\} \ge 1 - n \bigl(\frac{m e}{n k}\bigr)^k$. -/
theorem one_sub_mul_le_uniformBallsProb_allBinsBelowEvent (m : ℕ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 - (n : ℝ) * ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k ≤
      uniformBallsProb (allBinsBelowEvent m n k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  have hcard : ((n : ℝ) ^ m) ≤ ((allBinsBelowEvent m n k).card : ℝ) +
      ∑ j : Fin n, ((binLoadAtLeastEvent m n j k).card : ℝ) := by
    exact_mod_cast card_univ_le_card_allBinsBelow_add_sum m n k
  have hdiv : 1 ≤ uniformBallsProb (allBinsBelowEvent m n k) +
      ∑ j : Fin n, uniformBallsProb (binLoadAtLeastEvent m n j k) := by
    unfold uniformBallsProb
    rw [← Finset.sum_div, ← add_div, le_div_iff₀ hnm_pos, one_mul]; exact hcard
  have hsum : ∑ j : Fin n, uniformBallsProb (binLoadAtLeastEvent m n j k) ≤
      (n : ℝ) * ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k := by
    calc ∑ j : Fin n, uniformBallsProb (binLoadAtLeastEvent m n j k)
        ≤ ∑ _j : Fin n, ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k :=
          Finset.sum_le_sum fun j _ ↦ uniformBallsProb_binLoadAtLeastEvent_le m n j hk
      _ = (n : ℝ) * ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k := by simp
  linarith

/-! ### Theorem 2 (`thm:random_loading`): Asymptotic Tail Bounds in Three Regimes -/

/-- Continuous evaluation of the right-hand side $\bigl(\frac{m e}{n k}\bigr)^k$ of Equation (8)
(`eq:maxload_ub`), allowing substitution of real-valued asymptotic threshold functions $k(n)$. -/
noncomputable def maxLoadTailBound (m n k : ℝ) : ℝ := (m * Real.exp 1 / (n * k)) ^ k

theorem maxLoadTailBound_def (m n k : ℝ) :
    maxLoadTailBound m n k = (m * Real.exp 1 / (n * k)) ^ k := rfl

@[simp]
theorem maxLoadTailBound_natCast (m n k : ℕ) :
    maxLoadTailBound (m : ℝ) (n : ℝ) (k : ℝ) =
      ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k := by simp [maxLoadTailBound]

/-- `maxLoadTailBound` is monotone in the number of balls $m \ge 0$ for fixed $n > 0$ and $k > 0$.
-/
theorem maxLoadTailBound_mono_balls {m₁ m₂ n k : ℝ}
    (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂) (hn : 0 < n) (hk : 0 < k) :
    maxLoadTailBound m₁ n k ≤ maxLoadTailBound m₂ n k := by
  unfold maxLoadTailBound
  refine Real.rpow_le_rpow (by positivity) ?_ hk.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Real.exp_pos 1).le) (by positivity)

/-- `maxLoadTailBound` is antitone in the threshold $k$ on $[m/n, \infty)$ for $m > 0, n > 0$. -/
theorem maxLoadTailBound_anti {m n k₁ k₂ : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hk₁ : m / n ≤ k₁) (hk : k₁ ≤ k₂) :
    maxLoadTailBound m n k₂ ≤ maxLoadTailBound m n k₁ := by
  let g : ℝ → ℝ := fun x ↦ x * (Real.log (m / n) + 1 - Real.log x)
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt g (Real.log (m / n) - Real.log x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ y * (Real.log (m / n) + 1))
        (1 * (Real.log (m / n) + 1)) x := (hasDerivAt_id x).mul_const (Real.log (m / n) + 1)
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
    convert h1.sub h2 using 1
    · ext y; dsimp [g]; ring
    · rw [mul_inv_cancel₀ hx]; ring
  have hanti : AntitoneOn g (Set.Ici (m / n)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (m / n))
    · intro x hx
      exact (hderiv x (lt_of_lt_of_le (div_pos hm hn) hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x ((div_pos hm hn).trans hx).ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x ((div_pos hm hn).trans hx).ne').deriv]
      exact sub_nonpos.mpr (Real.log_le_log (div_pos hm hn) hx.le)
  have hge_eq : ∀ x : ℝ, 0 < x → maxLoadTailBound m n x = Real.exp (g x) := by
    intro x hx
    have hbase : 0 < m * Real.exp 1 / (n * x) := by positivity
    unfold maxLoadTailBound
    rw [Real.rpow_def_of_pos hbase]
    congr 1
    have hrew : m * Real.exp 1 / (n * x) = (m / n) * Real.exp 1 / x := by ring
    rw [hrew, Real.log_div (by positivity) hx.ne', Real.log_mul (div_pos hm hn).ne'
      (Real.exp_pos 1).ne', Real.log_exp]
    dsimp [g]; ring
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le (div_pos hm hn) hk₁
  have hk₂_pos : 0 < k₂ := hk₁_pos.trans_le hk
  rw [hge_eq k₁ hk₁_pos, hge_eq k₂ hk₂_pos, Real.exp_le_exp]
  exact hanti hk₁ (hk₁.trans hk) hk

/-- Exact discrete equivalence between `allBinsBelowEvent m n (⌊K⌋₊ + 1)` and the event
$\{\omega \mid \mathrm{maxBinLoad}\,\omega \le K\}$ for any $K \ge 0$. -/
theorem allBinsBelowEvent_succ_floor_eq (m n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    allBinsBelowEvent m n (⌊K⌋₊ + 1) =
      Finset.univ.filter (fun ω : BallsConfig m n ↦ (maxBinLoad ω : ℝ) ≤ K) := by
  ext ω
  simp only [allBinsBelowEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← maxBinLoad_lt_iff ω (Nat.succ_pos ⌊K⌋₊), Nat.lt_succ_iff, Nat.le_floor_iff hK]

/-- End-to-end discrete probability bridge: for $n \ge 1$, $0 < M$, $m \le M$, and $M / n \le K$,
$\Pr\{\mathrm{maxBinLoad}\,\omega \le K\} \ge 1 - n \cdot \mathrm{maxLoadTailBound}(M, n, K)$. -/
theorem one_sub_mul_maxLoadTailBound_le_uniformBallsProb_maxBinLoad_le
    {m n : ℕ} {M : ℝ} (K : ℝ) (hn : 1 ≤ n) (hM : 0 < M) (hm : (m : ℝ) ≤ M)
    (hK : M / (n : ℝ) ≤ K) :
    1 - (n : ℝ) * maxLoadTailBound M (n : ℝ) K ≤
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig m n ↦ (maxBinLoad ω : ℝ) ≤ K) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos hM hn_pos) hK
  set k : ℕ := ⌊K⌋₊ + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge
  have hK_lt_k : K < (k : ℝ) := by
    simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one K
  rw [← allBinsBelowEvent_succ_floor_eq m n hK_pos.le]
  have hbase := one_sub_mul_le_uniformBallsProb_allBinsBelowEvent m hn hk_ge
  rw [← maxLoadTailBound_natCast] at hbase
  have htail : maxLoadTailBound (m : ℝ) (n : ℝ) (k : ℝ) ≤ maxLoadTailBound M (n : ℝ) K :=
    (maxLoadTailBound_mono_balls (Nat.cast_nonneg m) hm hn_pos hk_pos).trans
      (maxLoadTailBound_anti hM hn_pos hK hK_lt_k.le)
  have hmul := mul_le_mul_of_nonneg_left htail hn_pos.le
  linarith


/-- Theorem 2(i) explicit bound (lines 520–528): when $m = d_1 n$ with $c_1 > 1$ and $d_1 \ge 1$,
substituting $k = \frac{c_1 \ln n}{\ln \ln n}$ into Equation (8) gives
$\bigl(\frac{m e}{n k}\bigr)^k \le \frac{1}{n^{c_1 - 1}}$ whenever $n > 1$, $\ln \ln n > 0$, and
$c_1 \ln(d_1 e \ln \ln n) \le \ln \ln n$. -/
theorem maxLoadTailBound_linear_le {d₁ c₁ n : ℝ}
    (hd₁ : 1 ≤ d₁) (hc₁ : 1 < c₁) (hn : 1 < n) (hlln : 0 < Real.log (Real.log n))
    (hlarge : c₁ * Real.log (d₁ * Real.exp 1 * Real.log (Real.log n)) ≤ Real.log (Real.log n)) :
    maxLoadTailBound (d₁ * n) n (c₁ * Real.log n / Real.log (Real.log n)) ≤
      1 / (n ^ (c₁ - 1)) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hln_pos : 0 < Real.log n := Real.log_pos hn
  set u := Real.log (Real.log n); set k := c₁ * Real.log n / u
  have hk_pos : 0 < k := by positivity
  have hnum_pos : 0 < d₁ * Real.exp 1 * u := by positivity
  have hden_pos : 0 < c₁ * Real.log n := by positivity
  have hbase_eq : d₁ * n * Real.exp 1 / (n * k) = (d₁ * Real.exp 1 * u) / (c₁ * Real.log n) := by
    dsimp [k]; have := hn_pos.ne'; have := hlln.ne'; field_simp
  have hbase_pos : 0 < d₁ * n * Real.exp 1 / (n * k) := by rw [hbase_eq]; positivity
  have hlog_den : u ≤ Real.log (c₁ * Real.log n) := Real.log_le_log hln_pos (by nlinarith)
  have hlog_base : Real.log (d₁ * n * Real.exp 1 / (n * k)) ≤
      Real.log (d₁ * Real.exp 1 * u) - u := by
    rw [hbase_eq, Real.log_div hnum_pos.ne' hden_pos.ne']; linarith
  have hprod : Real.log (d₁ * n * Real.exp 1 / (n * k)) * k ≤ -(c₁ - 1) * Real.log n := by
    calc Real.log (d₁ * n * Real.exp 1 / (n * k)) * k
        ≤ (Real.log (d₁ * Real.exp 1 * u) - u) * (c₁ * Real.log n / u) :=
          mul_le_mul_of_nonneg_right hlog_base hk_pos.le
      _ = (Real.log n / u) * (c₁ * Real.log (d₁ * Real.exp 1 * u) - c₁ * u) := by ring
      _ ≤ (Real.log n / u) * (u - c₁ * u) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = -(c₁ - 1) * Real.log n := by have := hlln.ne'; field_simp; ring
  unfold maxLoadTailBound
  rw [Real.rpow_def_of_pos hbase_pos, one_div, ← Real.rpow_neg hn_pos.le,
    Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
  linarith

/-- Theorem 2(i) multi-bin union bound (line 528):
$1 - n \cdot \mathrm{maxLoadTailBound}(d_1 n, n, k(n)) \ge 1 - 1 / n^{c_1 - 2}$. -/
theorem one_sub_mul_maxLoadTailBound_linear_ge {d₁ c₁ n : ℝ}
    (hd₁ : 1 ≤ d₁) (hc₁ : 1 < c₁) (hn : 1 < n) (hlln : 0 < Real.log (Real.log n))
    (hlarge : c₁ * Real.log (d₁ * Real.exp 1 * Real.log (Real.log n)) ≤ Real.log (Real.log n)) :
    1 - 1 / (n ^ (c₁ - 2)) ≤
      1 - n * maxLoadTailBound (d₁ * n) n (c₁ * Real.log n / Real.log (Real.log n)) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have h1 := maxLoadTailBound_linear_le hd₁ hc₁ hn hlln hlarge
  have hpow : n * (1 / n ^ (c₁ - 1)) = 1 / n ^ (c₁ - 2) := by
    calc n * (1 / n ^ (c₁ - 1))
        = n ^ (1 : ℝ) * n ^ (-(c₁ - 1)) := by rw [Real.rpow_one, one_div, Real.rpow_neg hn_pos.le]
      _ = n ^ ((1 : ℝ) + (-(c₁ - 1))) := (Real.rpow_add hn_pos 1 (-(c₁ - 1))).symm
      _ = n ^ (-(c₁ - 2)) := by congr 1; ring
      _ = 1 / n ^ (c₁ - 2) := by rw [Real.rpow_neg hn_pos.le, one_div]
  have h2 := (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans_eq hpow
  linarith

private theorem tendsto_log_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem eventually_mul_log_mul_le_log_log {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      c * Real.log (a * Real.log (Real.log (n : ℝ))) ≤ Real.log (Real.log (n : ℝ)) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.log (a * x) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log a / x + Real.log x / x) atTop (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_log_div_self_atTop
    rw [add_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← add_div, Real.log_mul ha.ne' hx.ne']
  have hev_u : ∀ᶠ x : ℝ in atTop, c * Real.log (a * x) ≤ x := by
    have hlt := hlim.eventually (gt_mem_nhds (one_div_pos.mpr hc))
    filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with x hx hx_pos
    have hcx := mul_lt_mul_of_pos_left ((div_lt_iff₀ hx_pos).mp hx) hc
    rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at hcx; exact hcx.le
  exact tendsto_log_log_natCast_atTop.eventually hev_u

/-- Theorem 2(i) asymptotic statement (`thm:random_loading`(i)): for $m = d_1 n$ with $d_1 \ge 1$
and $c_1 > 1$, $\mathrm{maxLoadTailBound}(d_1 n, n, k(n)) \le 1 / n^{c_1 - 1}$ holds for all
sufficiently large $n$. -/
theorem eventually_maxLoadTailBound_linear_le {d₁ c₁ : ℝ} (hd₁ : 1 ≤ d₁) (hc₁ : 1 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      maxLoadTailBound (d₁ * (n : ℝ)) (n : ℝ)
        (c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        1 / ((n : ℝ) ^ (c₁ - 1)) := by
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_log_natCast_atTop.eventually (eventually_gt_atTop 0),
    eventually_mul_log_mul_le_log_log (by positivity : 0 < d₁ * Real.exp 1)
      (zero_lt_one.trans hc₁)] with n hn hlln hlarge
  exact maxLoadTailBound_linear_le hd₁ hc₁ (Nat.one_lt_cast.mpr hn) hlln hlarge

/-- Theorem 2(i) high-probability convergence (line 529): for $c_1 > 2$,
$\lim_{n \to \infty} (1 - 1 / n^{c_1 - 2}) = 1$. -/
theorem tendsto_highProb_linear {c₁ : ℝ} (hc₁ : 2 < c₁) :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) ^ (c₁ - 2))) atTop (nhds 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (c₁ - 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hc₁)).comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) ^ (c₁ - 2))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  simpa using tendsto_const_nhds.sub hdiv

/-- Theorem 2(ii) explicit bound (lines 531–536): when $m = n \ln n$ with $c_4 > 1$ and
$k = \frac{c_4 (\ln n)^2}{\ln \ln n}$, Equation (8) yields
$\bigl(\frac{m e}{n k}\bigr)^k \le \exp(-(c_4 - 1)(\ln n)^2)$ whenever $n > 1$, $\ln \ln n > 0$,
and $c_4 \ln(e \ln \ln n) \le \ln \ln n$. -/
theorem maxLoadTailBound_nLogN_le {c₄ n : ℝ}
    (hc₄ : 1 < c₄) (hn : 1 < n) (hlln : 0 < Real.log (Real.log n))
    (hlarge : c₄ * Real.log (Real.exp 1 * Real.log (Real.log n)) ≤ Real.log (Real.log n)) :
    maxLoadTailBound (n * Real.log n) n (c₄ * (Real.log n) ^ 2 / Real.log (Real.log n)) ≤
      Real.exp (-(c₄ - 1) * (Real.log n) ^ 2) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hln_pos : 0 < Real.log n := Real.log_pos hn
  set u := Real.log (Real.log n); set k := c₄ * (Real.log n) ^ 2 / u
  have hk_pos : 0 < k := by positivity
  have hnum_pos : 0 < Real.exp 1 * u := by positivity
  have hden_pos : 0 < c₄ * Real.log n := by positivity
  have hbase_eq : n * Real.log n * Real.exp 1 / (n * k) =
      (Real.exp 1 * u) / (c₄ * Real.log n) := by
    dsimp [k]; have := hn_pos.ne'; have := hln_pos.ne'; have := hlln.ne'; field_simp
  have hbase_pos : 0 < n * Real.log n * Real.exp 1 / (n * k) := by rw [hbase_eq]; positivity
  have hlog_den : u ≤ Real.log (c₄ * Real.log n) := Real.log_le_log hln_pos (by nlinarith)
  have hlog_base : Real.log (n * Real.log n * Real.exp 1 / (n * k)) ≤
      Real.log (Real.exp 1 * u) - u := by
    rw [hbase_eq, Real.log_div hnum_pos.ne' hden_pos.ne']; linarith
  have hprod : Real.log (n * Real.log n * Real.exp 1 / (n * k)) * k ≤
      -(c₄ - 1) * (Real.log n) ^ 2 := by
    calc Real.log (n * Real.log n * Real.exp 1 / (n * k)) * k
        ≤ (Real.log (Real.exp 1 * u) - u) * (c₄ * (Real.log n) ^ 2 / u) :=
          mul_le_mul_of_nonneg_right hlog_base hk_pos.le
      _ = ((Real.log n) ^ 2 / u) * (c₄ * Real.log (Real.exp 1 * u) - c₄ * u) := by ring
      _ ≤ ((Real.log n) ^ 2 / u) * (u - c₄ * u) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = -(c₄ - 1) * (Real.log n) ^ 2 := by have := hlln.ne'; field_simp; ring
  unfold maxLoadTailBound; rw [Real.rpow_def_of_pos hbase_pos, Real.exp_le_exp]; exact hprod

/-- Theorem 2(ii) asymptotic tail bound (`thm:random_loading`(ii)): for $m = n \ln n$ and
$c_4 > 1$, $\mathrm{maxLoadTailBound}(n \ln n, n, k(n)) \le \exp(-(c_4 - 1)(\ln n)^2)$ holds for
all sufficiently large $n$. -/
theorem eventually_maxLoadTailBound_nLogN_le {c₄ : ℝ} (hc₄ : 1 < c₄) :
    ∀ᶠ n : ℕ in atTop,
      maxLoadTailBound ((n : ℝ) * Real.log (n : ℝ)) (n : ℝ)
        (c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
        Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) := by
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_log_natCast_atTop.eventually (eventually_gt_atTop 0),
    eventually_mul_log_mul_le_log_log (Real.exp_pos 1) (zero_lt_one.trans hc₄)]
    with n hn hlln hlarge
  exact maxLoadTailBound_nLogN_le hc₄ (Nat.one_lt_cast.mpr hn) hlln hlarge

/-- Line 536 asymptotic relation $\exp(-(c_4 - 1)(\ln n)^2) = o(1 / n^2)$ for $c_4 > 1$:
$\lim_{n \to \infty} \exp(-(c_4 - 1)(\ln n)^2) \cdot n^2 = 0$. -/
theorem tendsto_maxLoadTailBound_nLogN_mul_sq {c₄ : ℝ} (hc₄ : 1 < c₄) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ 2)
      atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun x : ℝ ↦ (c₄ - 1) * x - 2) atTop atTop :=
    Tendsto.atTop_add (Tendsto.const_mul_atTop (sub_pos.mpr hc₄) tendsto_id) tendsto_const_nhds
  have hneg : Tendsto (fun n : ℕ ↦ -(Real.log (n : ℝ) * ((c₄ - 1) * Real.log (n : ℝ) - 2)))
      atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_id.atTop_mul_atTop₀ hlin).comp hlog)
  refine (Real.tendsto_exp_atBot.comp hneg).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn; dsimp [Function.comp]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_sq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
    calc (n : ℝ) ^ 2
        = Real.exp (Real.log (n : ℝ)) * Real.exp (Real.log (n : ℝ)) := by
          rw [sq, Real.exp_log hn_pos]
      _ = Real.exp (2 * Real.log (n : ℝ)) := by rw [← Real.exp_add, ← two_mul]
  rw [hn_sq, ← Real.exp_add]; congr 1; ring

/-- Theorem 2(iii) bound (`thm:random_loading`(iii), lines 539–545): when $m = c_3 n^{d_2}$ with
$c_2 > 0, c_3 > 0$, and $n > 1$, substituting $k = e c_3 n^{d_2 - 1} + c_2 \ln n$ into
Equation (8) yields $\mathrm{maxLoadTailBound}(c_3 n^{d_2}, n, k) \le 1 / n^{c_2}$. -/
theorem maxLoadTailBound_poly_le {c₂ c₃ d₂ n : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hn : 1 < n) :
    maxLoadTailBound (c₃ * n ^ d₂) n (Real.exp 1 * c₃ * n ^ (d₂ - 1) + c₂ * Real.log n) ≤
      1 / (n ^ c₂) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hln_pos : 0 < Real.log n := Real.log_pos hn
  set A := Real.exp 1 * c₃ * n ^ (d₂ - 1); set B := c₂ * Real.log n
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hk_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hnum_eq : c₃ * n ^ d₂ * Real.exp 1 / n = A := by
    dsimp [A]
    have hpow : n ^ d₂ / n = n ^ (d₂ - 1) := by
      calc n ^ d₂ / n = n ^ d₂ / n ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = n ^ (d₂ - 1) := (Real.rpow_sub hn_pos d₂ 1).symm
    calc c₃ * n ^ d₂ * Real.exp 1 / n = Real.exp 1 * c₃ * (n ^ d₂ / n) := by ring
      _ = Real.exp 1 * c₃ * n ^ (d₂ - 1) := by rw [hpow]
  have hbase_eq : c₃ * n ^ d₂ * Real.exp 1 / (n * (A + B)) = A / (A + B) := by
    rw [← div_div, hnum_eq]
  have hlog_le : Real.log (A / (A + B)) ≤ -B / (A + B) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hA_pos hk_pos)
    have h2 : A / (A + B) - 1 = -B / (A + B) := by have := hk_pos.ne'; field_simp; ring
    linarith
  have hprod : Real.log (A / (A + B)) * (A + B) ≤ -c₂ * Real.log n := by
    calc Real.log (A / (A + B)) * (A + B)
        ≤ (-B / (A + B)) * (A + B) := mul_le_mul_of_nonneg_right hlog_le hk_pos.le
      _ = -B := div_mul_cancel₀ (-B) hk_pos.ne'
      _ = -c₂ * Real.log n := by dsimp [B]; ring
  unfold maxLoadTailBound
  change (c₃ * n ^ d₂ * Real.exp 1 / (n * (A + B))) ^ (A + B) ≤ 1 / n ^ c₂
  rw [hbase_eq, Real.rpow_def_of_pos (div_pos hA_pos hk_pos),
    one_div, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
  linarith

/-- Theorem 2(iii) multi-bin union bound (line 547): for $c_2 > 0, c_3 > 0$, and $n > 1$,
$1 - n \cdot \mathrm{maxLoadTailBound}(c_3 n^{d_2}, n, k(n)) \ge 1 - 1 / n^{c_2 - 1}$. -/
theorem one_sub_mul_maxLoadTailBound_poly_ge {c₂ c₃ d₂ n : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hn : 1 < n) :
    1 - 1 / (n ^ (c₂ - 1)) ≤
      1 - n * maxLoadTailBound (c₃ * n ^ d₂) n
        (Real.exp 1 * c₃ * n ^ (d₂ - 1) + c₂ * Real.log n) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have h1 := maxLoadTailBound_poly_le (d₂ := d₂) hc₂ hc₃ hn
  have hpow : n * (1 / n ^ c₂) = 1 / n ^ (c₂ - 1) := by
    calc n * (1 / n ^ c₂)
        = n ^ (1 : ℝ) * n ^ (-c₂) := by rw [Real.rpow_one, one_div, Real.rpow_neg hn_pos.le]
      _ = n ^ ((1 : ℝ) + (-c₂)) := (Real.rpow_add hn_pos 1 (-c₂)).symm
      _ = n ^ (-(c₂ - 1)) := by congr 1; ring
      _ = 1 / n ^ (c₂ - 1) := by rw [Real.rpow_neg hn_pos.le, one_div]
  have h2 := (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans_eq hpow
  linarith

/-- Theorem 2(iii) high-probability convergence (line 548): for $c_2 > 1$,
$\lim_{n \to \infty} (1 - 1 / n^{c_2 - 1}) = 1$. -/
theorem tendsto_highProb_poly {c₂ : ℝ} (hc₂ : 1 < c₂) :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) ^ (c₂ - 1))) atTop (nhds 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (c₂ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hc₂)).comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) ^ (c₂ - 1))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  simpa using tendsto_const_nhds.sub hdiv

private theorem tendsto_log_div_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_log_div_self_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
    filter_upwards [eventually_gt_atTop 1,
      tendsto_log_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with n hn hlln
    exact div_pos hlln (Real.log_pos (Nat.one_lt_cast.mpr hn))
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards with n
  simp [Function.comp, inv_div]

/-- End-to-end Theorem 2(i) (`thm:random_loading`, lines 500–529): for $d_1 \ge 1$ and $c_1 > 2$,
for all sufficiently large $n$ and every $m \le d_1 n$,
$\Pr\{\mathrm{maxBinLoad}\,\omega \le c_1 \ln n / \ln \ln n\} \ge 1 - 1 / n^{c_1 - 2}$. -/
theorem theorem_random_loading_part1 {d₁ c₁ : ℝ} (hd₁ : 1 ≤ d₁) (hc₁ : 2 < c₁) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ d₁ * (n : ℝ) →
      1 - 1 / ((n : ℝ) ^ (c₁ - 2)) ≤
        uniformBallsProb (Finset.univ.filter fun ω : BallsConfig m n ↦
          (maxBinLoad ω : ℝ) ≤ c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hc₁_gt : 1 < c₁ := by linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hK_atTop : Tendsto (fun n : ℕ ↦ c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
      atTop atTop := by
    have h := Tendsto.const_mul_atTop hc₁_pos tendsto_log_div_log_log_atTop
    simpa [mul_div_assoc] using h
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_log_natCast_atTop.eventually (eventually_gt_atTop 0),
    eventually_mul_log_mul_le_log_log (by positivity : 0 < d₁ * Real.exp 1) hc₁_pos,
    hK_atTop.eventually (eventually_ge_atTop d₁)] with n hn hlln hlarge hKd m hm
  have hn1 : 1 ≤ n := le_of_lt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_pos : 0 < d₁ * (n : ℝ) := by positivity
  have hK_ge : d₁ * (n : ℝ) / (n : ℝ) ≤ c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    rwa [mul_div_cancel_right₀ d₁ hn_pos.ne']
  exact (one_sub_mul_maxLoadTailBound_linear_ge hd₁ hc₁_gt (Nat.one_lt_cast.mpr hn) hlln hlarge)
    |>.trans (one_sub_mul_maxLoadTailBound_le_uniformBallsProb_maxBinLoad_le _ hn1 hM_pos hm hK_ge)

/-- End-to-end Theorem 2(ii) (`thm:random_loading`, lines 504–537): for $c_4 > 1$, for all
sufficiently large $n$ and every $m \le n \ln n$,
$\Pr\{\mathrm{maxBinLoad}\,\omega \le c_4 (\ln n)^2 / \ln \ln n\} \ge
1 - n \exp(-(c_4 - 1)(\ln n)^2)$. -/
theorem theorem_random_loading_part2 {c₄ : ℝ} (hc₄ : 1 < c₄) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) →
      1 - (n : ℝ) * Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) ≤
        uniformBallsProb (Finset.univ.filter fun ω : BallsConfig m n ↦
          (maxBinLoad ω : ℝ) ≤ c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) := by
  have hc₄_pos : 0 < c₄ := zero_lt_one.trans hc₄
  have hratio_atTop : Tendsto (fun n : ℕ ↦ c₄ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
      atTop atTop := by
    have h := Tendsto.const_mul_atTop hc₄_pos tendsto_log_div_log_log_atTop
    simpa [mul_div_assoc] using h
  filter_upwards [eventually_gt_atTop 1,
    eventually_maxLoadTailBound_nLogN_le hc₄,
    hratio_atTop.eventually (eventually_ge_atTop 1)] with n hn htail hrat m hm
  have hn1 : 1 ≤ n := le_of_lt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hM_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hln_pos
  have hK_ge : (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤
      c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) := by
    rw [mul_div_cancel_left₀ _ hn_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hrat hln_pos.le
    calc Real.log (n : ℝ)
        = Real.log (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.log (n : ℝ) * (c₄ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := hmul
      _ = c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) := by ring
  have h1 : 1 - (n : ℝ) * Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) ≤
      1 - (n : ℝ) * maxLoadTailBound ((n : ℝ) * Real.log (n : ℝ)) (n : ℝ)
        (c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) := by
    linarith [mul_le_mul_of_nonneg_left htail hn_pos.le]
  exact h1.trans
    (one_sub_mul_maxLoadTailBound_le_uniformBallsProb_maxBinLoad_le _ hn1 hM_pos hm hK_ge)

/-- Theorem 2(ii) polynomial high-probability corollary (lines 505, 536–537): for $c_4 > 1$,
for all sufficiently large $n$ and every $m \le n \ln n$,
$\Pr\{\mathrm{maxBinLoad}\,\omega \le c_4 (\ln n)^2 / \ln \ln n\} \ge 1 - 1 / n$. -/
theorem theorem_random_loading_part2_inv {c₄ : ℝ} (hc₄ : 1 < c₄) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) →
      1 - 1 / (n : ℝ) ≤
        uniformBallsProb (Finset.univ.filter fun ω : BallsConfig m n ↦
          (maxBinLoad ω : ℝ) ≤ c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ 2 ≤ 1 :=
    ((tendsto_maxLoadTailBound_nLogN_mul_sq hc₄).eventually (gt_mem_nhds zero_lt_one)).mono
      fun _ h ↦ h.le
  filter_upwards [eventually_gt_atTop 0, hsmall, theorem_random_loading_part2 hc₄]
    with n hn hsm hpart2 m hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbound : (n : ℝ) * Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    calc (n : ℝ) * Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ)
        = Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ 1 := hsm
  exact (by linarith : 1 - 1 / (n : ℝ) ≤
    1 - (n : ℝ) * Real.exp (-(c₄ - 1) * (Real.log (n : ℝ)) ^ 2)).trans (hpart2 m hm)

/-- End-to-end Theorem 2(iii) (`thm:random_loading`, lines 508–548): for $c_2 > 1$, $c_3 \ge 1$,
any $d_2 \in \mathbb{R}$ (in particular $d_2 > 1$), every $n \ge 2$, and every $m \le c_3 n^{d_2}$,
$\Pr\{\mathrm{maxBinLoad}\,\omega \le e c_3 n^{d_2 - 1} + c_2 \ln n\} \ge 1 - 1 / n^{c_2 - 1}$. -/
theorem theorem_random_loading_part3 {c₂ c₃ d₂ : ℝ} (hc₂ : 1 < c₂) (hc₃ : 1 ≤ c₃)
    {n m : ℕ} (hn : 2 ≤ n) (hm : (m : ℝ) ≤ c₃ * (n : ℝ) ^ d₂) :
    1 - 1 / ((n : ℝ) ^ (c₂ - 1)) ≤
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig m n ↦
        (maxBinLoad ω : ℝ) ≤
          Real.exp 1 * c₃ * (n : ℝ) ^ (d₂ - 1) + c₂ * Real.log (n : ℝ)) := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hn_gt : (1 : ℝ) < (n : ℝ) := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) from Nat.ofNat_le_cast.mpr hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans hc₂
  have hc₃_pos : 0 < c₃ := zero_lt_one.trans_le hc₃
  have hM_pos : 0 < c₃ * (n : ℝ) ^ d₂ := by positivity
  have hK_ge : c₃ * (n : ℝ) ^ d₂ / (n : ℝ) ≤
      Real.exp 1 * c₃ * (n : ℝ) ^ (d₂ - 1) + c₂ * Real.log (n : ℝ) := by
    have hpow : (n : ℝ) ^ d₂ / (n : ℝ) = (n : ℝ) ^ (d₂ - 1) := by
      calc (n : ℝ) ^ d₂ / (n : ℝ) = (n : ℝ) ^ d₂ / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (d₂ - 1) := (Real.rpow_sub hn_pos d₂ 1).symm
    have hdiv_eq : c₃ * (n : ℝ) ^ d₂ / (n : ℝ) = c₃ * (n : ℝ) ^ (d₂ - 1) := by
      rw [mul_div_assoc, hpow]
    rw [hdiv_eq]
    have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hpow_pos : 0 ≤ (n : ℝ) ^ (d₂ - 1) := (Real.rpow_pos_of_pos hn_pos _).le
    have hlog_pos : 0 ≤ c₂ * Real.log (n : ℝ) := mul_nonneg hc₂_pos.le (Real.log_pos hn_gt).le
    nlinarith [mul_nonneg hc₃_pos.le hpow_pos]
  exact (one_sub_mul_maxLoadTailBound_poly_ge (d₂ := d₂) hc₂_pos hc₃_pos hn_gt).trans
    (one_sub_mul_maxLoadTailBound_le_uniformBallsProb_maxBinLoad_le _ hn1 hM_pos hm hK_ge)

private theorem uniformBallsProb_le_one_aux {m n : ℕ} (hn : 1 ≤ n) (A : Finset (BallsConfig m n)) :
    uniformBallsProb A ≤ 1 := by
  rw [uniformBallsProb_def, div_le_one (pow_pos (Nat.cast_pos.mpr hn) m)]
  exact_mod_cast (Finset.card_le_univ A).trans_eq (by simp)

/-- High-probability convergence corollary for Theorem 2(i) (`thm:random_loading`, lines 500–529):
for $d_1 \ge 1$ and $c_1 > 2$, with $m(n) = \lfloor d_1 n \rfloor$,
$\lim_{n \to \infty} \Pr\{\mathrm{maxBinLoad}\,\omega \le c_1 \ln n / \ln \ln n\} = 1$. -/
theorem tendsto_theorem_random_loading_part1 {d₁ c₁ : ℝ} (hd₁ : 1 ≤ d₁) (hc₁ : 2 < c₁) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊d₁ * (n : ℝ)⌋₊ n ↦
        (maxBinLoad ω : ℝ) ≤ c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_highProb_linear hc₁)
    tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one_aux hn _)
  filter_upwards [eventually_ge_atTop 1, theorem_random_loading_part1 hd₁ hc₁] with n hn hpart1
  exact hpart1 ⌊d₁ * (n : ℝ)⌋₊ (Nat.floor_le (by positivity))

/-- High-probability convergence corollary for Theorem 2(ii) (`thm:random_loading`,
lines 504–537): for $c_4 > 1$, with $m(n) = \lfloor n \ln n \rfloor$,
$\lim_{n \to \infty} \Pr\{\mathrm{maxBinLoad}\,\omega \le c_4 (\ln n)^2 / \ln \ln n\} = 1$. -/
theorem tendsto_theorem_random_loading_part2 {c₄ : ℝ} (hc₄ : 1 < c₄) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊(n : ℝ) * Real.log (n : ℝ)⌋₊ n ↦
        (maxBinLoad ω : ℝ) ≤ c₄ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))))
      atTop (nhds 1) := by
  have hone_sub : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hone_sub tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one_aux hn _)
  filter_upwards [eventually_ge_atTop 1, theorem_random_loading_part2_inv hc₄] with n hn hpart2
  have hln_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  exact hpart2 ⌊(n : ℝ) * Real.log (n : ℝ)⌋₊ (Nat.floor_le (by positivity))

/-- High-probability convergence corollary for Theorem 2(iii) (`thm:random_loading`,
lines 508–548): for $c_2 > 1$, $c_3 \ge 1$, and any $d_2 \in \mathbb{R}$, with
$m(n) = \lfloor c_3 n^{d_2} \rfloor$,
$\lim_{n \to \infty} \Pr\{\mathrm{maxBinLoad}\,\omega \le e c_3 n^{d_2 - 1} + c_2 \ln n\} = 1$. -/
theorem tendsto_theorem_random_loading_part3 {c₂ c₃ d₂ : ℝ} (hc₂ : 1 < c₂) (hc₃ : 1 ≤ c₃) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊c₃ * (n : ℝ) ^ d₂⌋₊ n ↦
        (maxBinLoad ω : ℝ) ≤
          Real.exp 1 * c₃ * (n : ℝ) ^ (d₂ - 1) + c₂ * Real.log (n : ℝ)))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_highProb_poly hc₂)
    tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one_aux hn _)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hc₃_pos : 0 < c₃ := zero_lt_one.trans_le hc₃
  exact theorem_random_loading_part3 hc₂ hc₃ hn (Nat.floor_le (by positivity))

/-- Counterexample witness for the intermediate logarithm bound in the proof of Theorem 2(iii)
(`flashcodes.tex`, line 543): for all $A > 0$ and $B > 0$, $\ln A - \ln(A + B) > -B / A$, so the
step $\ln A - \ln(A + B) \le -B / A$ fails universally (whereas using denominator $A + B$ in
`maxLoadTailBound_poly_le` yields line 544 soundly). -/
theorem theorem2_part3_log_ineq_false {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ¬ (Real.log A - Real.log (A + B) ≤ -B / A) := by
  have hAB_pos : 0 < A + B := add_pos hA hB
  have hratio_gt : 1 < (A + B) / A := by
    rw [one_lt_div hA]; linarith
  have hlog : Real.log ((A + B) / A) < (A + B) / A - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hAB_pos hA) hratio_gt.ne'
  have hdiv : (A + B) / A - 1 = B / A := by
    have := hA.ne'; field_simp; ring
  rw [Real.log_div hAB_pos.ne' hA.ne', hdiv] at hlog
  rw [neg_div]
  linarith

/-- Concrete witness for the printed union-bound direction in the proof of Theorem 2(iii)
(`flashcodes.tex`, line 547): at $m = 2, n = 2, k = 2$,
$1 - n(me/(nk))^k < \Pr\{\tilde{E}_k\}$, showing line 547 printed $\le$ in place of $\ge$. -/
theorem theorem2_part3_union_bound_witness :
    1 - (2 : ℝ) * ((2 : ℝ) * Real.exp 1 / ((2 : ℝ) * (2 : ℝ))) ^ 2 <
      uniformBallsProb (allBinsBelowEvent 2 2 2) := by
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hbase_sq : ((2 : ℝ) * Real.exp 1 / ((2 : ℝ) * (2 : ℝ))) ^ 2 = (Real.exp 1 / 2) ^ 2 := by
    ring
  have hlhs : 1 - (2 : ℝ) * ((2 : ℝ) * Real.exp 1 / ((2 : ℝ) * (2 : ℝ))) ^ 2 < (0 : ℝ) := by
    rw [hbase_sq]
    have hgt : (1 : ℝ) < Real.exp 1 / 2 := by linarith
    have hsq : (1 : ℝ) < (Real.exp 1 / 2) ^ 2 := by nlinarith
    linarith
  have hcard : 1 ≤ (allBinsBelowEvent 2 2 2).card := by
    let ω₀ : BallsConfig 2 2 := fun i ↦ if i = 0 then 0 else 1
    refine Finset.card_pos.mpr ⟨ω₀, ?_⟩
    simp only [allBinsBelowEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    fin_cases j <;> decide
  have hrhs_pos : (0 : ℝ) < uniformBallsProb (allBinsBelowEvent 2 2 2) := by
    rw [uniformBallsProb_def]
    exact div_pos (Nat.cast_pos.mpr hcard) (by norm_num)
  exact hlhs.trans hrhs_pos

/-! ### Remark 6: Vanishing Fraction of Usable Charge Levels for Constant $q$ -/

/-- Remark 6 (lines 560–572): when $q$ is a constant independent of $n$, the fraction
$\frac{\ln \ln n}{\ln n}$ of total cell capacity $n(q-1)$ utilized before block erasure under
random single-cell loading converges to $0$ as $n \to \infty$. -/
theorem tendsto_log_log_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
  tendsto_log_div_self_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-! ### Theorem 3 (`thm:gamma1`) and Remark 7: Raab–Steger Root and Storage Efficiency -/

/-- The Raab–Steger root function $f_c(x) = x(\ln c - \ln x + 1) + 1 - c$ from Theorem 3
(Equation on line 588), whose largest root $d(c) > c$ governs the maximum bin load
$(d(c) - 1)\ln n \le L \le d(c)\ln n$ when $m = c n \ln n$. -/
noncomputable def raabStegerFunc (c x : ℝ) : ℝ := x * (Real.log c - Real.log x + 1) + 1 - c

theorem raabStegerFunc_def (c x : ℝ) :
    raabStegerFunc c x = x * (Real.log c - Real.log x + 1) + 1 - c := rfl

@[simp]
theorem raabStegerFunc_self (c : ℝ) : raabStegerFunc c c = 1 := by unfold raabStegerFunc; ring

/-- For $x \ne 0$, the derivative of `raabStegerFunc c` at $x$ is $\ln c - \ln x$. -/
theorem hasDerivAt_raabStegerFunc (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (raabStegerFunc c) (Real.log c - Real.log x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y * (Real.log c + 1)) (1 * (Real.log c + 1)) x :=
    (hasDerivAt_id x).mul_const (Real.log c + 1)
  have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  have h3 : HasDerivAt (fun y : ℝ ↦ y * (Real.log c + 1) - y * Real.log y + (1 - c))
      (1 * (Real.log c + 1) - (1 * Real.log x + x * x⁻¹)) x :=
    (h1.sub h2).add_const (1 - c)
  convert h3 using 1
  · ext y; unfold raabStegerFunc; ring
  · rw [mul_inv_cancel₀ hx]; ring

/-- For $c > 0$, `raabStegerFunc c` is strictly decreasing on $[c, \infty)$. -/
theorem strictAntiOn_raabStegerFunc {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (raabStegerFunc c) (Set.Ici c) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici c)
  · intro x hx
    exact (hasDerivAt_raabStegerFunc c (lt_of_lt_of_le hc hx).ne').continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ici] at hx
    rw [(hasDerivAt_raabStegerFunc c (hc.trans hx).ne').deriv]
    exact sub_neg.mpr (Real.log_lt_log hc hx)

/-- Evaluating `raabStegerFunc c` at $x_{\max} = e^2(c + 1) > c$ yields a strictly negative value
for every $c > 0$. -/
theorem raabStegerFunc_exp_two_mul_add_one_lt_zero {c : ℝ} (hc : 0 < c) :
    raabStegerFunc c (Real.exp 2 * (c + 1)) < 0 := by
  set x := Real.exp 2 * (c + 1)
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hexp_ge_one : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hx_ge : c + 1 ≤ x := by dsimp [x]; nlinarith
  have hlt_x : Real.exp 2 * c < x := by dsimp [x]; linarith
  have hlog_lt : 2 + Real.log c < Real.log x := by
    have hlog_prod : Real.log (Real.exp 2 * c) = 2 + Real.log c := by
      rw [Real.log_mul hexp_pos.ne' hc.ne', Real.log_exp]
    rw [← hlog_prod]; exact Real.log_lt_log (by positivity) hlt_x
  unfold raabStegerFunc; change x * (Real.log c - Real.log x + 1) + 1 - c < 0; nlinarith

/-- For every $c > 0$, there exists a unique root $d > c$ of the Raab–Steger equation
$d(\ln c - \ln d + 1) + 1 - c = 0$ (Theorem 3, line 588). -/
theorem existsUnique_raabStegerRoot {c : ℝ} (hc : 0 < c) :
    ∃! d : ℝ, c < d ∧ raabStegerFunc c d = 0 := by
  set b := Real.exp 2 * (c + 1)
  have hexp_ge_one : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hcb : c ≤ b := by dsimp [b]; nlinarith
  have hcont : ContinuousOn (raabStegerFunc c) (Set.Icc c b) := fun x hx ↦
    (hasDerivAt_raabStegerFunc c (lt_of_lt_of_le hc hx.1).ne').continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (raabStegerFunc c b) (raabStegerFunc c c) := by
    rw [Set.mem_Icc, raabStegerFunc_self]
    exact ⟨(raabStegerFunc_exp_two_mul_add_one_lt_zero hc).le, zero_le_one⟩
  obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc' hcb hcont h0_mem
  have hcd : c < d := by
    rcases eq_or_lt_of_le hd_mem.1 with rfl | hlt
    · exfalso; rw [raabStegerFunc_self] at hd_eq; exact one_ne_zero hd_eq
    · exact hlt
  refine ⟨d, ⟨hcd, hd_eq⟩, fun d' ⟨hcd', hd'_eq⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictAntiOn_raabStegerFunc hc hcd'.le hcd.le hlt]
  · linarith [strictAntiOn_raabStegerFunc hc hcd.le hcd'.le hgt]

/-- The unique root $d(c) > c$ of `raabStegerFunc c d = 0` for $c > 0$ (and $0$ when $c \le 0$). -/
noncomputable def raabStegerRoot (c : ℝ) : ℝ :=
  if hc : 0 < c then Classical.choose (existsUnique_raabStegerRoot hc).exists else 0

theorem lt_raabStegerRoot {c : ℝ} (hc : 0 < c) : c < raabStegerRoot c := by
  simp only [raabStegerRoot, hc, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_raabStegerRoot hc).exists).1

theorem raabStegerFunc_raabStegerRoot {c : ℝ} (hc : 0 < c) :
    raabStegerFunc c (raabStegerRoot c) = 0 := by
  simp only [raabStegerRoot, hc, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_raabStegerRoot hc).exists).2

/-- Lambert-$W$ implicit characterization of the Raab–Steger root equation (Theorem 3, line 589):
for $c > 0$ and $d > 0$, $d(\ln c - \ln d + 1) + 1 - c = 0$ holds if and only if
$(-c/d) e^{-c/d} = -e^{-1 - 1/d}$ (i.e., $c = -d\, W(-e^{-1 - 1/d})$). -/
theorem raabStegerFunc_eq_zero_iff_lambertW {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    raabStegerFunc c d = 0 ↔ (-c / d) * Real.exp (-c / d) = -Real.exp (-1 - 1 / d) := by
  have hcd_pos : 0 < c / d := div_pos hc hd
  have hlhs : (-c / d) * Real.exp (-c / d) =
      -Real.exp (Real.log c - Real.log d - c / d) := by
    calc (-c / d) * Real.exp (-c / d)
        = -(Real.exp (Real.log (c / d)) * Real.exp (-c / d)) := by
          rw [Real.exp_log hcd_pos]; ring
      _ = -Real.exp (Real.log c - Real.log d - c / d) := by
          rw [← Real.exp_add, Real.log_div hc.ne' hd.ne']; congr 2; ring
  rw [hlhs, neg_inj, Real.exp_eq_exp]; unfold raabStegerFunc
  have hd_ne : d ≠ 0 := hd.ne'
  constructor
  · intro h; apply mul_left_cancel₀ hd_ne
    calc d * (Real.log c - Real.log d - c / d)
        = d * (Real.log c - Real.log d + 1) + 1 - c - d - 1 := by field_simp; ring
      _ = 0 - d - 1 := by rw [h]
      _ = d * (-1 - 1 / d) := by field_simp; ring
  · intro h
    have hmul : d * (Real.log c - Real.log d - c / d) = d * (-1 - 1 / d) :=
      congr_arg (fun z ↦ d * z) h
    have h1 : d * (Real.log c - Real.log d - c / d) =
        d * (Real.log c - Real.log d + 1) - d - c := by field_simp; ring
    have h2 : d * (-1 - 1 / d) = -d - 1 := by field_simp
    linarith

/-- Theorem 3 logarithmic-regime storage efficiency identity (`thm:gamma1`, lines 591–593):
for $n = l^k$ ($\ln n = k \ln l$), $m = c n (k \ln l)$, and $q - 1 = \theta (k \ln l)$,
$\gamma = \frac{m (k \ln l)}{n (q - 1)} = \frac{c}{\theta} k \ln l$. -/
theorem storageEfficiency_logRegime_eq {n k l : ℕ} {c θ q : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hl : 2 ≤ l) (hθ : θ ≠ 0)
    (hq : q - 1 = θ * ((k : ℝ) * Real.log (l : ℝ))) :
    ((c * (n : ℝ) * ((k : ℝ) * Real.log (l : ℝ))) * ((k : ℝ) * Real.log (l : ℝ))) /
        ((n : ℝ) * (q - 1)) =
      (c / θ) * ((k : ℝ) * Real.log (l : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hl_gt : (1 : ℝ) < (l : ℝ) := by
    linarith [show (2 : ℝ) ≤ (l : ℝ) from Nat.ofNat_le_cast.mpr hl]
  have hlog_ne : Real.log (l : ℝ) ≠ 0 := (Real.log_pos hl_gt).ne'
  rw [hq]; field_simp

/-- Theorem 3 linear-regime storage efficiency identity (`thm:gamma1`, lines 595–598):
for $n = l^k$ ($\ln n = k \ln l$), $m = c n$, and $q - 1 = \frac{k \ln l}{\ln((k \ln l) / c)}$,
$\gamma = \frac{m (k \ln l)}{n (q - 1)} = c \ln\bigl(\frac{k \ln l}{c}\bigr)$. -/
theorem storageEfficiency_linearRegime_eq {n k l : ℕ} {c q : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hl : 2 ≤ l)
    (hlog_ratio : Real.log ((k : ℝ) * Real.log (l : ℝ) / c) ≠ 0)
    (hq : q - 1 = ((k : ℝ) * Real.log (l : ℝ)) /
      Real.log ((k : ℝ) * Real.log (l : ℝ) / c)) :
    ((c * (n : ℝ)) * ((k : ℝ) * Real.log (l : ℝ))) / ((n : ℝ) * (q - 1)) =
      c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hl_gt : (1 : ℝ) < (l : ℝ) := by
    linarith [show (2 : ℝ) ≤ (l : ℝ) from Nat.ofNat_le_cast.mpr hl]
  have hlog_ne : Real.log (l : ℝ) ≠ 0 := (Real.log_pos hl_gt).ne'
  rw [hq]; field_simp

/-- Remark 7 logarithmic-regime normalized efficiency (lines 600–603): when
$\gamma = \frac{c}{\theta} k \ln l$, $\frac{\gamma}{k \ln l} = \frac{c}{\theta}$. -/
theorem normStorageEfficiency_logRegime_eq {k l : ℕ} {c θ : ℝ} (hk : 0 < k) (hl : 2 ≤ l) :
    ((c / θ) * ((k : ℝ) * Real.log (l : ℝ))) / ((k : ℝ) * Real.log (l : ℝ)) = c / θ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hl_gt : (1 : ℝ) < (l : ℝ) := by
    linarith [show (2 : ℝ) ≤ (l : ℝ) from Nat.ofNat_le_cast.mpr hl]
  have hlog_ne : Real.log (l : ℝ) ≠ 0 := (Real.log_pos hl_gt).ne'
  exact mul_div_cancel_right₀ (c / θ) (mul_ne_zero hk_ne hlog_ne)

/-- Remark 7 constant-$q$ limit (lines 604–608): when
$\gamma(k) = c \ln\bigl(\frac{k \ln l}{c}\bigr)$ with $c > 0$ and $l \ge 2$,
$\lim_{k \to \infty} \frac{\gamma(k)}{k \ln l} = 0$. -/
theorem tendsto_normStorageEfficiency_constQ_atTop {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ (c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c)) /
      ((k : ℝ) * Real.log (l : ℝ))) atTop (nhds 0) := by
  have hl_gt : (1 : ℝ) < (l : ℝ) := by
    linarith [show (2 : ℝ) ≤ (l : ℝ) from Nat.ofNat_le_cast.mpr hl]
  have hlog_pos : 0 < Real.log (l : ℝ) := Real.log_pos hl_gt
  have hu : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (l : ℝ) / c) atTop atTop := by
    have h1 := Tendsto.atTop_mul_const (div_pos hlog_pos hc) tendsto_natCast_atTop_atTop
    simpa [mul_div_assoc] using h1
  refine (tendsto_log_div_self_atTop.comp hu).congr' ?_
  filter_upwards with k; dsimp [Function.comp]
  have hc_ne : c ≠ 0 := hc.ne'; field_simp

/-! ### Explicit Discrepancy Witnesses for Theorem 3 & Remark 7 (`README.md`) -/

/-- Discrepancy witness for Theorem 3 (linear regime, lines 575 and 595–598): for $l = 2, k = 4$
($n = 16, \ln n = 4 \ln 2$) and $c = m / n = 2$, the proof's capacity threshold
$q - 1 = \frac{\ln n}{\ln((\ln n)/c)} = \frac{4 \ln 2}{\ln(2 \ln 2)}$ (line 597) is strictly
distinct from the ball-per-bin ratio $c = 2$. -/
theorem linearRegime_threshold_ne_ballRatio :
    (4 * Real.log 2) / Real.log (4 * Real.log 2 / 2) ≠ (2 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log zero_lt_two hexp1_gt
  have hratio_eq : 4 * Real.log 2 / 2 = 2 * Real.log 2 := by ring
  rw [hratio_eq]
  have hlog_lt : Real.log (2 * Real.log 2) < 2 * Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.log 2)]
  intro hEq
  have hden_ne : Real.log (2 * Real.log 2) ≠ 0 := fun hzero ↦ by
    rw [hzero, div_zero] at hEq; norm_num at hEq
  have hmul : 4 * Real.log 2 = 2 * Real.log (2 * Real.log 2) := (div_eq_iff hden_ne).mp hEq
  linarith

/-- Discrepancy witness for Theorem 3 and Remark 7 (logarithmic regime, lines 576, 591–593, 603):
at $c = 1$, $d(1) > 2$, so $\theta = d(1) - 1 > 1 = c$ ($\theta \ne c$) and
$\frac{c}{\theta} \ne \frac{\theta}{c}$. -/
theorem logRegime_theta_ne_one :
    let θ := raabStegerRoot 1 - 1
    1 < θ ∧ θ ≠ 1 ∧ (1 : ℝ) / θ ≠ θ / (1 : ℝ) := by
  dsimp
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log zero_lt_two hexp1_gt
  have hf2_pos : 0 < raabStegerFunc 1 2 := by unfold raabStegerFunc; rw [Real.log_one]; linarith
  have hd_pos : 0 < (1 : ℝ) := zero_lt_one
  have hroot_zero : raabStegerFunc 1 (raabStegerRoot 1) = 0 := raabStegerFunc_raabStegerRoot hd_pos
  have hgt_two : 2 < raabStegerRoot 1 := by
    by_contra hle; push Not at hle
    have hgt_one : 1 < raabStegerRoot 1 := lt_raabStegerRoot hd_pos
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq] at hroot_zero; linarith
    · linarith [strictAntiOn_raabStegerFunc hd_pos hgt_one.le (by norm_num : (1 : ℝ) ≤ 2) hlt]
  have hθ_gt : 1 < raabStegerRoot 1 - 1 := by linarith
  refine ⟨hθ_gt, hθ_gt.ne', fun hrecip ↦ ?_⟩
  have hθ_pos : 0 < raabStegerRoot 1 - 1 := zero_lt_one.trans hθ_gt
  have hsq : (raabStegerRoot 1 - 1) ^ 2 = 1 := by linarith [(div_eq_iff hθ_pos.ne').mp hrecip]
  nlinarith

end Papers.arxiv_0910_2005
