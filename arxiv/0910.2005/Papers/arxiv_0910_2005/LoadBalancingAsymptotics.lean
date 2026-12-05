module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_0910_2005.LoadBalancingCode

/-!
# Section IV-B: Load-Balancing Trajectory Bounds, Conjecture 1, and Remarks 8–9

Formalizes the trajectory termination and stopping-time bounds, Conjecture 1 (`thm:gamma2`),
and Remarks 8–9 (`rem:If--is`) of Section IV-B of Fan Zhang and Henry D. Pfister,
*Modulation Codes for Flash Memory Based on Load-Balancing Theory* (`arXiv:0910.2005v1`).

## Main definitions and results

* `cellL1Norm_stateTrajectory_loadBalFull_succ`, `exists_le_cellMaxCharge_loadBalFull`,
  `cellStoppingTime_loadBalFull_le`, `loadBalRewriteCount`, `loadBalRewriteCount_le_mul_pred`,
  `loadBalRealizedEfficiency`, `loadBalRealizedEfficiency_le_k`: unconditional trajectory
  termination, stopping-time upper bound $l^{k+1}(q - 1) + 1$, rewrite count before erasure, and
  realized storage efficiency bound $\gamma(\omega) \le k$ for `loadBalEncodeFull`.
* `cellL1Norm_stateTrajectory_loadBal_succ`, `exists_le_cellMaxCharge_loadBal`,
  `cellStoppingTime_loadBal_le`, `loadBalLiteralRewriteCount`,
  `loadBalLiteralRewriteCount_le_mul_pred`, `loadBalLiteralRealizedEfficiency`,
  `loadBalLiteralRealizedEfficiency_le_k`: corresponding trajectory termination, stopping-time,
  rewrite-count, and realized-efficiency bounds for the literal encoder `loadBalEncode`.
* `uniformLoadBalProb`, `loadBalLogThreshold`, `loadBalModerateThreshold`,
  `LoadBalancingEfficiencyConjecture`, `loadBalancingEfficiencyConjecture_iff`,
  `LoadBalancingEfficiencyConjecture.binaryGaloisField`,
  `loadBalancingEfficiencyConjecture_canonical`:
  uniform finite trajectory probability, logarithmic threshold $q - 1 = \lceil c \ln(2^{k+1})
  \rceil$, moderate-$q$ threshold $q - 1 = \lceil (1 + \varepsilon) (\ln \ln(2^{k+1})) / \ln 2
  \rceil$, and parameter-free formulation of Conjecture 1 (`thm:gamma2`) over all zero-preserving
  bijections $h_k : \mathbb{Z}_{2^{k+1}} \simeq \mathrm{GF}(2^{k+1})$.
* `conjecture1_const_q_ne_loglog_threshold`, `conjecture1_const_q_ne_loglog_sixteen`,
  `conjecture1_literal_constQ_false_at_one`, `tendsto_loadBalConstRegimeCoeff_atTop_zero`,
  `eventually_loadBalConstRegimeTarget_lt_k`, `tendsto_loadBalConstRegimeTarget_atTop`: asymptotic,
  $n = 16$, and $c = 1, k = 1$ ($q = 2, n = 4$) discrepancy witnesses and asymptotic target growth
  for
  the constant-$q$ vs. $(\ln \ln n)/\ln 2$ threshold conflation.
* `loadBalLogRegimeEfficiency`, `tendsto_loadBalMaxLoadRatio_logRegime`,
  `loadBalConstRegimeEfficiency`, `binaryStorageEfficiencyUpperBound_eq`,
  `storageEfficiency_le_k_of_binary`, `gamma1Comparison`, `gamma2Comparison`,
  `gamma2Comparison_pow_two_succ`, `gamma1Comparison_pow_two_succ`,
  `tendsto_gamma1_div_gamma2_atTop_zero`, `tendsto_gamma1_div_gamma2_pow_two_succ_atTop_zero`,
  `tendsto_gamma1_nats_div_gamma2_atTop_zero`, `eventually_gamma1_lt_gamma2`: proof-sketch
  identities, Remark 8 binary optimality, and Remark 9 asymptotic dominance
  $\gamma_1(n) / \gamma_2(n) \to 0$.
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open Filter Topology
open scoped BigOperators

/-! ### Trajectory Termination and Stopping-Time Bounds (Repaired & Literal Codes) -/

/-- Every step of the repaired load-balancing trajectory increases the $\ell_1$ norm by $1$. -/
theorem cellL1Norm_stateTrajectory_loadBalFull_succ {l k : ℕ} [NeZero l]
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (x : ℕ → ZMod (l ^ k)) (t : ℕ) :
    cellL1Norm (stateTrajectory (loadBalEncodeFull h) (zeroCellState (l ^ (k + 1))) x (t + 1)) =
      cellL1Norm (stateTrajectory (loadBalEncodeFull h) (zeroCellState (l ^ (k + 1))) x t) + 1 :=
  cellL1Norm_loadBalEncodeFull h _ (x t)

/-- Unconditional termination of the repaired load-balancing trajectory: for any input sequence,
some cell reaches charge level $q$ in finitely many steps. -/
theorem exists_le_cellMaxCharge_loadBalFull {l k : ℕ} [NeZero l]
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (q : ℕ) (x : ℕ → ZMod (l ^ k)) :
    ∃ t, q ≤ cellMaxCharge
      (stateTrajectory (loadBalEncodeFull h) (zeroCellState (l ^ (k + 1))) x t) :=
  exists_le_cellMaxCharge_of_step_l1Norm _ fun t ↦ by
    rw [cellL1Norm_stateTrajectory_loadBalFull_succ]

/-- The stopping time of the repaired load-balancing trajectory is unconditionally bounded by
$l^{k+1}(q - 1) + 1$. -/
theorem cellStoppingTime_loadBalFull_le {l k : ℕ} [NeZero l]
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (q : ℕ) (x : ℕ → ZMod (l ^ k)) :
    cellStoppingTime q
      (stateTrajectory (loadBalEncodeFull h) (zeroCellState (l ^ (k + 1))) x)
      (exists_le_cellMaxCharge_loadBalFull h q x) ≤ l ^ (k + 1) * (q - 1) + 1 :=
  cellStoppingTime_le_succ_mul_pred _ fun t ↦ by
    rw [cellL1Norm_stateTrajectory_loadBalFull_succ]

/-- Exact number of operational rewrites strictly before erasure for the repaired binary
load-balancing modulation code (`loadBalEncodeFull h`) on a finite input sequence
$\omega : \mathrm{Fin}(2^{k+1} q) \to \mathbb{Z}_{2^k}$ extended by $0$. -/
noncomputable def loadBalRewriteCount {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) (q : ℕ)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℕ :=
  let x : ℕ → ZMod (2 ^ k) := fun t ↦ if ht : t < 2 ^ (k + 1) * q then ω ⟨t, ht⟩ else 0
  cellStoppingTime q
    (stateTrajectory (loadBalEncodeFull h) (zeroCellState (2 ^ (k + 1))) x)
    (exists_le_cellMaxCharge_loadBalFull h q x) - 1

/-- The operational rewrite count before erasure satisfies $R(\omega) \le 2^{k+1}(q - 1)$. -/
theorem loadBalRewriteCount_le_mul_pred {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) (q : ℕ)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) :
    loadBalRewriteCount h q ω ≤ 2 ^ (k + 1) * (q - 1) := by
  unfold loadBalRewriteCount
  exact Nat.sub_le_of_le_add (cellStoppingTime_loadBalFull_le h q _)

/-- Realized storage efficiency $\frac{R(\omega)\, k}{2^{k+1}(q - 1)}$ of the repaired binary
load-balancing modulation code (`loadBalEncodeFull h`) on input sequence $\omega$. -/
noncomputable def loadBalRealizedEfficiency {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) (q : ℕ)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℝ :=
  storageEfficiency (2 ^ (k + 1)) q (loadBalRewriteCount h q ω : ℝ) (k : ℝ)

/-- For $q > 1$, the realized storage efficiency of the repaired binary load-balancing code is
always bounded above by $k$. -/
theorem loadBalRealizedEfficiency_le_k {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) {q : ℕ} (hq : 1 < q)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) :
    loadBalRealizedEfficiency h q ω ≤ (k : ℝ) := by
  unfold loadBalRealizedEfficiency
  have hR : (loadBalRewriteCount h q ω : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * ((q : ℝ) - 1) := by
    have hcast : (loadBalRewriteCount h q ω : ℝ) ≤ ((2 ^ (k + 1) * (q - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (loadBalRewriteCount_le_mul_pred h q ω)
    simpa [Nat.cast_sub (by omega : 1 ≤ q)] using hcast
  exact storageEfficiency_le_infoPerWrite (Nat.pow_pos (by omega)) hq hR (Nat.cast_nonneg k)

/-- Every step of the literal load-balancing trajectory increases the $\ell_1$ norm by $1$. -/
theorem cellL1Norm_stateTrajectory_loadBal_succ {l k : ℕ} [NeZero l]
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (x : ℕ → ZMod (l ^ k)) (t : ℕ) :
    cellL1Norm (stateTrajectory (loadBalEncode h) (zeroCellState (l ^ (k + 1))) x (t + 1)) =
      cellL1Norm (stateTrajectory (loadBalEncode h) (zeroCellState (l ^ (k + 1))) x t) + 1 :=
  cellL1Norm_loadBalEncode h _ (x t)

/-- Unconditional termination of the literal load-balancing trajectory: for any input sequence,
some cell reaches charge level $q$ in finitely many steps. -/
theorem exists_le_cellMaxCharge_loadBal {l k : ℕ} [NeZero l]
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (q : ℕ) (x : ℕ → ZMod (l ^ k)) :
    ∃ t, q ≤ cellMaxCharge
      (stateTrajectory (loadBalEncode h) (zeroCellState (l ^ (k + 1))) x t) :=
  exists_le_cellMaxCharge_of_step_l1Norm _ fun t ↦ by
    rw [cellL1Norm_stateTrajectory_loadBal_succ]

/-- The stopping time of the literal load-balancing trajectory is unconditionally bounded by
$l^{k+1}(q - 1) + 1$. -/
theorem cellStoppingTime_loadBal_le {l k : ℕ} [NeZero l]
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (q : ℕ) (x : ℕ → ZMod (l ^ k)) :
    cellStoppingTime q
      (stateTrajectory (loadBalEncode h) (zeroCellState (l ^ (k + 1))) x)
      (exists_le_cellMaxCharge_loadBal h q x) ≤ l ^ (k + 1) * (q - 1) + 1 :=
  cellStoppingTime_le_succ_mul_pred _ fun t ↦ by
    rw [cellL1Norm_stateTrajectory_loadBal_succ]

/-- Exact number of operational rewrites strictly before erasure for the literal binary
load-balancing modulation code (`loadBalEncode h`) on a finite input sequence
$\omega : \mathrm{Fin}(2^{k+1} q) \to \mathbb{Z}_{2^k}$ extended by $0$. -/
noncomputable def loadBalLiteralRewriteCount {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) (q : ℕ)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℕ :=
  let x : ℕ → ZMod (2 ^ k) := fun t ↦ if ht : t < 2 ^ (k + 1) * q then ω ⟨t, ht⟩ else 0
  cellStoppingTime q
    (stateTrajectory (loadBalEncode h) (zeroCellState (2 ^ (k + 1))) x)
    (exists_le_cellMaxCharge_loadBal h q x) - 1

/-- The operational rewrite count before erasure for the literal load-balancing code satisfies
$R_{\mathrm{lit}}(\omega) \le 2^{k+1}(q - 1)$. -/
theorem loadBalLiteralRewriteCount_le_mul_pred {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) (q : ℕ)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) :
    loadBalLiteralRewriteCount h q ω ≤ 2 ^ (k + 1) * (q - 1) := by
  unfold loadBalLiteralRewriteCount
  exact Nat.sub_le_of_le_add (cellStoppingTime_loadBal_le h q _)

/-- Realized storage efficiency $\frac{R_{\mathrm{lit}}(\omega)\, k}{2^{k+1}(q - 1)}$ of the
literal binary load-balancing modulation code (`loadBalEncode h`) on input sequence $\omega$. -/
noncomputable def loadBalLiteralRealizedEfficiency {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) (q : ℕ)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℝ :=
  storageEfficiency (2 ^ (k + 1)) q (loadBalLiteralRewriteCount h q ω : ℝ) (k : ℝ)

/-- For $q > 1$, the realized storage efficiency of the literal binary load-balancing code is
always bounded above by $k$. -/
theorem loadBalLiteralRealizedEfficiency_le_k {k : ℕ} {H : Type*} [Field H]
    (h : ZMod (2 ^ (k + 1)) ≃ H) {q : ℕ} (hq : 1 < q)
    (ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) :
    loadBalLiteralRealizedEfficiency h q ω ≤ (k : ℝ) := by
  unfold loadBalLiteralRealizedEfficiency
  have hR : (loadBalLiteralRewriteCount h q ω : ℝ) ≤
      ((2 ^ (k + 1) : ℕ) : ℝ) * ((q : ℝ) - 1) := by
    have hcast : (loadBalLiteralRewriteCount h q ω : ℝ) ≤
        ((2 ^ (k + 1) * (q - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (loadBalLiteralRewriteCount_le_mul_pred h q ω)
    simpa [Nat.cast_sub (by omega : 1 ≤ q)] using hcast
  exact storageEfficiency_le_infoPerWrite (Nat.pow_pos (by omega)) hq hR (Nat.cast_nonneg k)

/-! ### Uniform Trajectory Measure and Conjecture 1 (`thm:gamma2`) -/

/-- Uniform counting probability over i.i.d. uniform input sequences
$\omega : \mathrm{Fin}(2^{k+1} q) \to \mathbb{Z}_{2^k}$ for the binary load-balancing
modulation code. -/
noncomputable def uniformLoadBalProb (k q : ℕ)
    (P : (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) /
    (Fintype.card (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℝ)

theorem uniformLoadBalProb_nonneg (k q : ℕ)
    (P : (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) → Prop) :
    0 ≤ uniformLoadBalProb k q P := by
  unfold uniformLoadBalProb; positivity

theorem uniformLoadBalProb_le_one (k q : ℕ)
    (P : (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) → Prop) :
    uniformLoadBalProb k q P ≤ 1 := by
  classical
  unfold uniformLoadBalProb
  have hpos : (0 : ℝ) < (Fintype.card (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; positivity
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le (Finset.univ :
    Finset (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k))) P)

/-- Canonical probability bridge: `uniformLoadBalProb k q P` agrees with Mathlib's product
probability measure of `PaperLib`'s `(PMF.uniformFintype (ZMod (2 ^ k))).toMeasure`. -/
theorem uniformLoadBalProb_eq_measurePi (k q : ℕ)
    (P : (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) → Prop) :
    uniformLoadBalProb k q P =
      (MeasureTheory.Measure.pi fun _ : Fin (2 ^ (k + 1) * q) ↦
        (PMF.uniformFintype (ZMod (2 ^ k))).toMeasure).real {ω | P ω} := by
  classical
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  let ν : MeasureTheory.Measure (ZMod (2 ^ k)) :=
    (PMF.uniformFintype (ZMod (2 ^ k))).toMeasure
  have : MeasureTheory.IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  have hν : ∀ a : ZMod (2 ^ k), ν {a} = ((2 ^ k : ℕ) : ENNReal)⁻¹ := fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a),
      PMF.uniformFintype_apply, ZMod.card]
  let μ : MeasureTheory.Measure (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) :=
    MeasureTheory.Measure.pi fun _ ↦ ν
  have hsingle : ∀ ω : Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k),
      μ {ω} = (((2 ^ k : ℕ) : ENNReal) ^ (2 ^ (k + 1) * q))⁻¹ := fun ω ↦ by
    rw [MeasureTheory.Measure.pi_singleton]
    simp [hν, ENNReal.inv_pow]
  let A : Finset (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) := Finset.univ.filter P
  have hmeas :
      μ {ω | P ω} = (A.card : ENNReal) * (((2 ^ k : ℕ) : ENNReal) ^ (2 ^ (k + 1) * q))⁻¹ := by
    have hbi : {ω | P ω} = ⋃ ω ∈ A, ({ω} : Set (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k))) := by
      ext ω; simp [A]
    rw [hbi, MeasureTheory.measure_biUnion_finset]
    · simp [hsingle]
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro _ _
      exact measurableSet_singleton _
  unfold uniformLoadBalProb
  change ((A.card : ℝ) / (Fintype.card (Fin (2 ^ (k + 1) * q) → ZMod (2 ^ k)) : ℝ)) =
    (μ {ω | P ω}).toReal
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    div_eq_mul_inv]

/-- Charge-level threshold $q = \lceil c \ln(2^{k+1}) \rceil + 1$ for the logarithmic regime
of Conjecture 1 (`thm:gamma2`), so $q - 1 = \lceil c \ln n \rceil$ with $n = 2^{k+1}$. -/
noncomputable def loadBalLogThreshold (c : ℝ) (k : ℕ) : ℕ :=
  ⌈c * Real.log ((2 : ℝ) ^ (k + 1))⌉₊ + 1

/-- Charge-level threshold $q = \lceil (1 + \varepsilon) \frac{\ln \ln(2^{k+1})}{\ln 2} \rceil + 1$
for the moderate-$q$ ($m = c n$) regime in the proof sketch of Conjecture 1, so
$q - 1 \sim (1 + \varepsilon) \frac{\ln \ln n}{\ln 2}$ as $n = 2^{k+1} \to \infty$. -/
noncomputable def loadBalModerateThreshold (ε : ℝ) (k : ℕ) : ℕ :=
  ⌈(1 + ε) * (Real.log (Real.log ((2 : ℝ) ^ (k + 1))) / Real.log 2)⌉₊ + 1

/-- **Conjecture 1** (`thm:gamma2`, Section IV-B of Zhang & Pfister, `arXiv:0910.2005v1`):
under i.i.d. uniform inputs $\omega_t \in \mathbb{Z}_{2^k}$ for the binary load-balancing
modulation code (`loadBalEncodeFull (h k)` on $n = 2^{k+1}$ cells, for any family of
zero-preserving bijections $h_k : \mathbb{Z}_{2^{k+1}} \simeq \mathrm{GF}(2^{k+1})$ with
$h_k(0) = 0$):
1. In the logarithmic regime $q - 1 = \lceil c \ln n \rceil$ ($c > 0$), the realized storage
   efficiency concentrates at $k$ with probability $1 - o(1)$ as $k \to \infty$.
2. In the moderate-$q$ ($m = c n$) regime of the proof sketch (lines 693–695), at capacity
   threshold $q - 1 = \lceil (1 + \varepsilon) (\ln \ln n) / \ln 2 \rceil$, at least
   $\lfloor c n \rfloor$ rewrites succeed before erasure and the realized storage efficiency is
   at least $\frac{1 - \varepsilon}{1 + \varepsilon} \frac{c \ln 2}{\ln \ln n} k$ with
   probability $1 - o(1)$ as $k \to \infty$. -/
def LoadBalancingEfficiencyConjecture : Prop :=
  ∀ (h : ∀ k : ℕ, ZMod (2 ^ (k + 1)) ≃ GaloisField 2 (k + 1)), (∀ k, h k 0 = 0) →
    (∀ c > 0, ∀ ε > 0,
      Tendsto (fun k : ℕ ↦
        uniformLoadBalProb k (loadBalLogThreshold c k) fun ω ↦
          |loadBalRealizedEfficiency (h k)
            (loadBalLogThreshold c k) ω / (k : ℝ) - 1| ≤ ε)
        atTop (nhds 1)) ∧
    (∀ c > 0, ∀ ε > 0,
      Tendsto (fun k : ℕ ↦
        uniformLoadBalProb k (loadBalModerateThreshold ε k) fun ω ↦
          (⌊c * ((2 ^ (k + 1) : ℕ) : ℝ)⌋₊ ≤
            loadBalRewriteCount (h k)
              (loadBalModerateThreshold ε k) ω) ∧
          ((1 - ε) / (1 + ε) *
            ((c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ)) ≤
            loadBalRealizedEfficiency (h k)
              (loadBalModerateThreshold ε k) ω))
        atTop (nhds 1))

@[simp] theorem loadBalancingEfficiencyConjecture_iff :
    LoadBalancingEfficiencyConjecture ↔
      ∀ (h : ∀ k : ℕ, ZMod (2 ^ (k + 1)) ≃ GaloisField 2 (k + 1)), (∀ k, h k 0 = 0) →
        (∀ c > 0, ∀ ε > 0,
          Tendsto (fun k : ℕ ↦
            uniformLoadBalProb k (loadBalLogThreshold c k) fun ω ↦
              |loadBalRealizedEfficiency (h k)
                (loadBalLogThreshold c k) ω / (k : ℝ) - 1| ≤ ε)
            atTop (nhds 1)) ∧
        (∀ c > 0, ∀ ε > 0,
          Tendsto (fun k : ℕ ↦
            uniformLoadBalProb k (loadBalModerateThreshold ε k) fun ω ↦
              (⌊c * ((2 ^ (k + 1) : ℕ) : ℝ)⌋₊ ≤
                loadBalRewriteCount (h k)
                  (loadBalModerateThreshold ε k) ω) ∧
              ((1 - ε) / (1 + ε) *
                ((c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ)) ≤
                loadBalRealizedEfficiency (h k)
                  (loadBalModerateThreshold ε k) ω))
            atTop (nhds 1)) := Iff.rfl

/-- Projection of `LoadBalancingEfficiencyConjecture` onto the canonical zero-preserving bijection
`zmodEquivBinaryGaloisField`. -/
theorem LoadBalancingEfficiencyConjecture.binaryGaloisField
    (hConj : LoadBalancingEfficiencyConjecture) :
    (∀ c > 0, ∀ ε > 0,
      Tendsto (fun k : ℕ ↦
        uniformLoadBalProb k (loadBalLogThreshold c k) fun ω ↦
          |loadBalRealizedEfficiency (zmodEquivBinaryGaloisField k)
            (loadBalLogThreshold c k) ω / (k : ℝ) - 1| ≤ ε)
        atTop (nhds 1)) ∧
    (∀ c > 0, ∀ ε > 0,
      Tendsto (fun k : ℕ ↦
        uniformLoadBalProb k (loadBalModerateThreshold ε k) fun ω ↦
          (⌊c * ((2 ^ (k + 1) : ℕ) : ℝ)⌋₊ ≤
            loadBalRewriteCount (zmodEquivBinaryGaloisField k)
              (loadBalModerateThreshold ε k) ω) ∧
          ((1 - ε) / (1 + ε) *
            ((c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ)) ≤
            loadBalRealizedEfficiency (zmodEquivBinaryGaloisField k)
              (loadBalModerateThreshold ε k) ω))
        atTop (nhds 1)) :=
  hConj zmodEquivBinaryGaloisField zmodEquivBinaryGaloisField_zero

/-- Specialization of `LoadBalancingEfficiencyConjecture` to `zmodEquivBinaryGaloisField`. -/
theorem loadBalancingEfficiencyConjecture_canonical
    (hConj : LoadBalancingEfficiencyConjecture) :
    (∀ c > 0, ∀ ε > 0,
      Tendsto (fun k : ℕ ↦
        uniformLoadBalProb k (loadBalLogThreshold c k) fun ω ↦
          |loadBalRealizedEfficiency (zmodEquivBinaryGaloisField k)
            (loadBalLogThreshold c k) ω / (k : ℝ) - 1| ≤ ε)
        atTop (nhds 1)) ∧
    (∀ c > 0, ∀ ε > 0,
      Tendsto (fun k : ℕ ↦
        uniformLoadBalProb k (loadBalModerateThreshold ε k) fun ω ↦
          (⌊c * ((2 ^ (k + 1) : ℕ) : ℝ)⌋₊ ≤
            loadBalRewriteCount (zmodEquivBinaryGaloisField k)
              (loadBalModerateThreshold ε k) ω) ∧
          ((1 - ε) / (1 + ε) *
            ((c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ)) ≤
            loadBalRealizedEfficiency (zmodEquivBinaryGaloisField k)
              (loadBalModerateThreshold ε k) ω))
        atTop (nhds 1)) :=
  hConj.binaryGaloisField

/-- Discrepancy witness for the parameter-symbol conflation in Conjecture 1: the statement writes
$q - 1 = c$ (a constant independent of $n$) while the proof sketch equates
$q - 1 = \frac{\ln \ln n}{\ln 2}$. For every constant $c \in \mathbb{R}$,
$c < \frac{\ln \ln n}{\ln 2}$ (hence $c \ne \frac{\ln \ln n}{\ln 2}$) for all sufficiently
large $n$. -/
theorem conjecture1_const_q_ne_loglog_threshold (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c < Real.log (Real.log (n : ℝ)) / Real.log 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const hlog2_pos
  exact hll.eventually (eventually_gt_atTop c)

private theorem exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hlt := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  rw [Real.exp_neg] at hhalf
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 1 := by
    simpa [inv_mul_cancel₀ (ne_of_gt hpos)] using mul_lt_mul_of_pos_right hhalf hpos
  linarith

/-- Concrete numerical witness at $c = 1, n = 16$: $\frac{\ln \ln 16}{\ln 2} \ne 1$. -/
theorem conjecture1_const_q_ne_loglog_sixteen :
    Real.log (Real.log (16 : ℝ)) / Real.log 2 ≠ 1 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : Real.exp 2 < 16 := by
    have hpow : Real.exp 2 = Real.exp (1 / 2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc Real.exp (1 / 2 : ℝ) ^ 4 < (2 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ exp_half_lt_two (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ = 16 := by norm_num
  have h2_lt : (2 : ℝ) < Real.log 16 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hlog2_lt : Real.log 2 < Real.log (Real.log 16) :=
    Real.log_lt_log (by norm_num) h2_lt
  exact ne_of_gt ((one_lt_div hlog2_pos).mpr hlog2_lt)

/-- Concrete witness at constant $q = 2$ ($c = 1$) and $k = 1$ ($n = 4$): every trajectory
$\omega$ satisfies $\gamma(\omega) \le 1 < \frac{1 \cdot \ln 2}{\ln \ln(2^2)} \cdot 1$,
showing why literal constant $q - 1 = c$ cannot equal $\frac{c \ln 2}{\ln \ln n} k$. -/
theorem conjecture1_literal_constQ_false_at_one
    (ω : Fin (2 ^ (1 + 1) * 2) → ZMod (2 ^ 1)) :
    loadBalRealizedEfficiency (zmodEquivBinaryGaloisField 1) 2 ω ≤ 1 ∧
      1 < (1 * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ 2))) * 1 := by
  have hle : loadBalRealizedEfficiency (zmodEquivBinaryGaloisField 1) 2 ω ≤ 1 := by
    simpa using loadBalRealizedEfficiency_le_k (zmodEquivBinaryGaloisField 1)
      (by decide : 1 < 2) ω
  refine ⟨hle, ?_⟩
  have hexp1_lt4 : Real.exp 1 < 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    have h := mul_lt_mul'' exp_half_lt_two exp_half_lt_two
      (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    linarith
  have h1_lt_log4 : (1 : ℝ) < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt4
  have hll4_pos : 0 < Real.log (Real.log 4) := Real.log_pos h1_lt_log4
  have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have h4_lt_exp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h := mul_lt_mul'' h2_lt_exp1 h2_lt_exp1 (by norm_num) (by norm_num)
    linarith
  have hlog4_lt2 : Real.log 4 < 2 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (by norm_num) h4_lt_exp2
  have hll4_lt_log2 : Real.log (Real.log 4) < Real.log 2 :=
    Real.log_lt_log (by linarith) hlog4_lt2
  have hdiv : 1 < Real.log 2 / Real.log (Real.log 4) := (one_lt_div hll4_pos).mpr hll4_lt_log2
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hdiv

private theorem tendsto_log_two_pow_succ_atTop :
    Tendsto (fun k : ℕ ↦ Real.log ((2 : ℝ) ^ (k + 1))) atTop atTop := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hk1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hlog2_pos
  refine hk1.congr fun k ↦ ?_
  rw [Real.log_pow]; push_cast; ring

/-- The prefactor $\frac{c \ln 2}{\ln \ln(2^{k+1})}$ of the moderate-$q$ / constant-$q$ proof
sketch converges to $0$ as $k \to \infty$ for every $c \in \mathbb{R}$. -/
theorem tendsto_loadBalConstRegimeCoeff_atTop_zero (c : ℝ) :
    Tendsto (fun k : ℕ ↦
      c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_log_two_pow_succ_atTop)

/-- Unlike the $k = 1, c = 1$ witness (`conjecture1_literal_constQ_false_at_one`), for large $k$
the proof-sketch target $\frac{c \ln 2}{\ln \ln(2^{k+1})} k$ eventually drops strictly below the
information-theoretic upper bound $k$ (since $\frac{c \ln 2}{\ln \ln(2^{k+1})} \to 0$). -/
theorem eventually_loadBalConstRegimeTarget_lt_k (c : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ) < (k : ℝ) := by
  have hlt : ∀ᶠ k : ℕ in atTop,
      c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1))) < 1 :=
    (tendsto_loadBalConstRegimeCoeff_atTop_zero c).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt, eventually_ge_atTop 1] with k hcoeff hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa using mul_lt_mul_of_pos_right hcoeff hk_pos

/-- Despite its prefactor tending to $0$, the proof-sketch target efficiency
$\frac{c \ln 2}{\ln \ln(2^{k+1})} k$ diverges to $+\infty$ as $k \to \infty$ for every $c > 0$. -/
theorem tendsto_loadBalConstRegimeTarget_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      (c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ)) atTop atTop := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have h_loglog : Tendsto (fun k : ℕ ↦
      Real.log (Real.log ((2 : ℝ) ^ (k + 1))) / Real.log ((2 : ℝ) ^ (k + 1)))
      atTop (nhds 0) :=
    hlog_div.comp tendsto_log_two_pow_succ_atTop
  have h_inv_k : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_ratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (c * (k : ℝ)))
      atTop (nhds (1 / c)) := by
    have hadd : Tendsto (fun k : ℕ ↦ ((1 : ℝ) + 1 / (k : ℝ)) / c)
        atTop (nhds (((1 : ℝ) + 0) / c)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add h_inv_k).div_const c
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  have h_recip : Tendsto (fun k : ℕ ↦
      Real.log (Real.log ((2 : ℝ) ^ (k + 1))) / (c * Real.log 2 * (k : ℝ)))
      atTop (nhds 0) := by
    have hmul := h_ratio.mul h_loglog
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hlog_pow : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; ring
    rw [hlog_pow]
    field_simp [ne_of_gt hc, hlog2_ne, hk_ne, hk1_ne]
  have h_pos : ∀ᶠ k : ℕ in atTop,
      0 < Real.log (Real.log ((2 : ℝ) ^ (k + 1))) / (c * Real.log 2 * (k : ℝ)) := by
    have hll_gt : ∀ᶠ k : ℕ in atTop, 0 < Real.log (Real.log ((2 : ℝ) ^ (k + 1))) :=
      (Real.tendsto_log_atTop.comp tendsto_log_two_pow_succ_atTop).eventually
        (eventually_gt_atTop 0)
    filter_upwards [hll_gt, eventually_ge_atTop 1] with k hll hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h_nhdsWithin : Tendsto (fun k : ℕ ↦
      Real.log (Real.log ((2 : ℝ) ^ (k + 1))) / (c * Real.log 2 * (k : ℝ)))
      atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_recip h_pos
  refine (tendsto_inv_nhdsGT_zero.comp h_nhdsWithin).congr' ?_
  filter_upwards with k
  simp only [Function.comp_apply, inv_div]
  ring

/-! ### Proof-Sketch Derivations, Remark 8, and Remark 9 -/

private theorem logb_two_two : Real.logb 2 (2 : ℝ) = 1 :=
  div_self (ne_of_gt (Real.log_pos (by norm_num)))
private theorem logb_two_pow_two (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, logb_two_two, mul_one]

/-- Proof-sketch derivation of Conjecture 1 in the logarithmic regime (line 692): when
$m = c n \ln n$ writes each store $\log_2(2^k)$ bits at capacity threshold $q - 1 = c \ln n$,
the storage efficiency $\gamma = \frac{c n \ln n \log_2(2^k)}{n c \ln n}$ equals $k$. -/
theorem loadBalLogRegimeEfficiency {n k : ℕ} {c : ℝ} (hn : 1 < n) (hc : c ≠ 0) :
    ((c * (n : ℝ) * Real.log (n : ℝ)) * Real.logb 2 ((2 : ℝ) ^ k)) /
      ((n : ℝ) * (c * Real.log (n : ℝ))) = (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (Nat.one_lt_cast.mpr hn))
  rw [logb_two_pow_two]
  have hdenom : (n : ℝ) * (c * Real.log (n : ℝ)) ≠ 0 :=
    mul_ne_zero (ne_of_gt hn_pos) (mul_ne_zero hc hlog)
  calc ((c * (n : ℝ) * Real.log (n : ℝ)) * (k : ℝ)) / ((n : ℝ) * (c * Real.log (n : ℝ)))
      = (((n : ℝ) * (c * Real.log (n : ℝ))) * (k : ℝ)) / ((n : ℝ) * (c * Real.log (n : ℝ))) := by
        ring_nf
    _ = (k : ℝ) := mul_div_cancel_left₀ (k : ℝ) hdenom

/-- Proof-sketch asymptotic approximation in the logarithmic regime (line 690): for $c > 0$,
$\lim_{n \to \infty} \frac{c \ln n - 1 + (\ln \ln n)/\ln 2}{c \ln n} = 1$. -/
theorem tendsto_loadBalMaxLoadRatio_logRegime {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      (c * Real.log (n : ℝ) - 1 + Real.log (Real.log (n : ℝ)) / Real.log 2) /
        (c * Real.log (n : ℝ))) atTop (nhds 1) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (c * Real.log (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc hlog_atTop)
  have h2_aux : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have h2 : Tendsto (fun n : ℕ ↦
      (Real.log (Real.log (n : ℝ)) / Real.log 2) / (c * Real.log (n : ℝ))) atTop (nhds 0) := by
    have hconst : Tendsto (fun n : ℕ ↦
        (1 / (c * Real.log 2)) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        atTop (nhds ((1 / (c * Real.log 2)) * 0)) :=
      tendsto_const_nhds.mul (h2_aux.comp hlog_atTop)
    rw [mul_zero] at hconst; exact hconst.congr fun n ↦ by ring
  have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
  rw [sub_zero, add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hcl : c * Real.log (n : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hc) (ne_of_gt (Real.log_pos (Nat.one_lt_cast.mpr hn)))
  rw [add_div, sub_div, div_self hcl]

/-- Proof-sketch derivation of Conjecture 1 in the constant-$q$ regime (lines 693–695): when
$m = c n$ writes each store $\log_2(2^k)$ bits at normalized threshold
$q - 1 = \frac{\ln \ln n}{\ln 2}$, the storage efficiency is
$\gamma = \frac{c n \log_2(2^k)}{n (q - 1)} = \frac{c \ln 2}{\ln \ln n} k$. -/
theorem loadBalConstRegimeEfficiency {n k : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ((c * (n : ℝ)) * Real.logb 2 ((2 : ℝ) ^ k)) /
      ((n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log 2)) =
      (c * Real.log 2 / Real.log (Real.log (n : ℝ))) * (k : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [logb_two_pow_two]
  calc ((c * (n : ℝ)) * (k : ℝ)) / ((n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log 2))
      = ((n : ℝ) * (c * (k : ℝ))) / ((n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log 2)) := by
        ring_nf
    _ = (c * (k : ℝ)) / (Real.log (Real.log (n : ℝ)) / Real.log 2) := mul_div_mul_left _ _ hn_ne
    _ = (c * Real.log 2 / Real.log (Real.log (n : ℝ))) * (k : ℝ) := by
        rw [div_div_eq_mul_div]; ring

/-- **Remark 8** (lines 698–704): when $l = 2$, the information-theoretic storage-efficiency
upper bound $k \log_2 l$ of Equation (7) (`eq:storage_efficiency_bound`) simplifies to $k$,
matching the asymptotic efficiency $\gamma = k$ of the load-balancing modulation code in the
logarithmic regime $q - 1 = c \ln n$. -/
theorem binaryStorageEfficiencyUpperBound_eq (k : ℕ) :
    (k : ℝ) * Real.logb 2 (2 : ℝ) = (k : ℝ) := by rw [logb_two_two, mul_one]

theorem storageEfficiency_le_k_of_binary {n q k : ℕ} {expectedRewrites infoPerWrite : ℝ}
    (hn : 0 < n) (hq : 1 < q) (hR : expectedRewrites ≤ (n : ℝ) * ((q : ℝ) - 1))
    (hI_nonneg : 0 ≤ infoPerWrite) (hI : infoPerWrite ≤ (k : ℝ) * Real.logb 2 (2 : ℝ)) :
    storageEfficiency n q expectedRewrites infoPerWrite ≤ (k : ℝ) := by
  rw [← binaryStorageEfficiencyUpperBound_eq k]
  exact storageEfficiency_le_mul_logb hn hq hR hI_nonneg hI

/-- **Remark 9** (`rem:If--is`, line 713): storage efficiency
$\gamma_1(n) = c \ln\frac{\log_2 n}{c}$ of the binary self-randomized modulation code in the
constant-$q$ regime when both codes are evaluated at cell count $n$. -/
noncomputable def gamma1Comparison (c : ℝ) (n : ℝ) : ℝ := c * Real.log (Real.logb 2 n / c)

/-- **Remark 9** (`rem:If--is`, line 714): storage efficiency
$\gamma_2(n) = \frac{c \ln 2}{\ln \ln n} \log_2\frac{n}{2}$ of the binary load-balancing modulation
code in the constant-$q$ regime at cell count $n$. -/
noncomputable def gamma2Comparison (c : ℝ) (n : ℝ) : ℝ :=
  (c * Real.log 2 / Real.log (Real.log n)) * Real.logb 2 (n / 2)

/-- At $n = 2^{k+1}$, $\log_2(n / 2) = k$, so
$\gamma_2(2^{k+1}) = \frac{c \ln 2}{\ln \ln 2^{k+1}} k$. -/
theorem gamma2Comparison_pow_two_succ (c : ℝ) (k : ℕ) :
    gamma2Comparison c ((2 : ℝ) ^ (k + 1)) =
      (c * Real.log 2 / Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) * (k : ℝ) := by
  unfold gamma2Comparison; congr 1
  rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num), logb_two_pow_two]

/-- At $n = 2^{k+1}$, $\log_2 n = k + 1$, so $\gamma_1(2^{k+1}) = c \ln\frac{k + 1}{c}$. -/
theorem gamma1Comparison_pow_two_succ (c : ℝ) (k : ℕ) :
    gamma1Comparison c ((2 : ℝ) ^ (k + 1)) = c * Real.log (((k : ℝ) + 1) / c) := by
  unfold gamma1Comparison; congr 2
  rw [logb_two_pow_two (k + 1), Nat.cast_add, Nat.cast_one]

/-- **Remark 9** (`rem:If--is`, line 715): for any $c > 0$ in the constant-$q$ regime, the ratio
$\frac{\gamma_1(n)}{\gamma_2(n)}$ of the self-randomized storage efficiency to the load-balancing
storage efficiency converges to $0$ as $n \to \infty$. -/
theorem tendsto_gamma1_div_gamma2_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ gamma1Comparison c (n : ℝ) / gamma2Comparison c (n : ℝ))
      atTop (nhds 0) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc
  let A : ℝ := Real.log (c * Real.log 2)
  have hy_tendsto : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_num1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h_num2 := (tendsto_const_nhds (x := A)).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  rw [mul_zero] at h_num2
  have h_exp0 := (tendsto_const_nhds (x := Real.log 2)).mul
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
  rw [mul_zero] at h_exp0
  have h_num := h_num1.sub h_num2; rw [sub_zero] at h_num
  have h_den := (tendsto_const_nhds (x := (1 : ℝ))).sub h_exp0; rw [sub_zero] at h_den
  have h_quo_y := h_num.div h_den one_ne_zero; rw [zero_div] at h_quo_y
  refine (h_quo_y.comp hy_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop 3] with n hn
  dsimp [Function.comp]; unfold gamma1Comparison gamma2Comparison Real.logb
  have hn_gt3 : (3 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt : Real.log 2 < Real.log (n : ℝ) := Real.log_lt_log (by norm_num) hn_gt2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans hlog2_pos hlogn_gt
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
  have hexp_neg : Real.exp (-Real.log (Real.log (n : ℝ))) = (Real.log (n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hlogn_pos]
  have hlog_div : Real.log (Real.log (n : ℝ) / Real.log 2 / c) =
      Real.log (Real.log (n : ℝ)) - A := by
    dsimp [A]
    rw [div_div, Real.log_div hlogn_ne (mul_ne_zero hlog2_ne hc_ne), mul_comm c (Real.log 2)]
  have hlog_half : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 :=
    Real.log_div (ne_of_gt hn_pos) (by norm_num)
  rw [hlog_div, hlog_half, pow_zero, pow_one, hexp_neg]
  have hden_ne : Real.log (n : ℝ) - Real.log 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlogn_gt)
  field_simp [hc_ne, hlog2_ne, hlogn_ne, hden_ne]

/-- **Remark 9** (`rem:If--is`): explicit $n = 2^{k+1}$ as $k \to \infty$ limit of the
efficiency ratio $\frac{\gamma_1(2^{k+1})}{\gamma_2(2^{k+1})} \to 0$. -/
theorem tendsto_gamma1_div_gamma2_pow_two_succ_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      gamma1Comparison c ((2 : ℝ) ^ (k + 1)) / gamma2Comparison c ((2 : ℝ) ^ (k + 1)))
      atTop (nhds 0) := by
  have hpow_atTop : Tendsto (fun k : ℕ ↦ 2 ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp (tendsto_add_atTop_nat 1)
  exact ((tendsto_gamma1_div_gamma2_atTop_zero hc).comp hpow_atTop).congr fun k ↦ by
    simp only [Function.comp, Nat.cast_pow, Nat.cast_ofNat]

/-- **Remark 9** (`rem:If--is`) paired with Theorem 3 (`thm:gamma1`, line 598): using
Theorem 3's nat-measured efficiency $\gamma_1(k) = c \ln\bigl(\frac{k \ln 2}{c}\bigr)$ at
$n = 2^k$ cells against $\gamma_2(2^{k+1})$, we also have
$\frac{c \ln((k \ln 2)/c)}{\gamma_2(2^{k+1})} \to 0$ as $k \to \infty$. -/
theorem tendsto_gamma1_nats_div_gamma2_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      (c * Real.log ((k : ℝ) * Real.log 2 / c)) / gamma2Comparison c ((2 : ℝ) ^ (k + 1)))
      atTop (nhds 0) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hinv_k : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv_k1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hk_div_k1 : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (nhds 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_k1
    refine hsub.congr' ?_
    filter_upwards with k
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]; ring
  have h_log_fac : Tendsto (fun k : ℕ ↦
      c * Real.log ((k : ℝ) * Real.log 2 / ((k : ℝ) + 1)))
      atTop (nhds (c * Real.log (Real.log 2))) := by
    have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 2 / ((k : ℝ) + 1))
        atTop (nhds (Real.log 2)) := by
      simpa [div_mul_eq_mul_div] using hk_div_k1.mul_const (Real.log 2)
    exact tendsto_const_nhds.mul ((Real.continuousAt_log hlog2_ne).tendsto.comp hmul)
  have h_log_div_k : Tendsto (fun k : ℕ ↦
      Real.log (((k : ℝ) + 1) * Real.log 2) / (c * Real.log 2 * (k : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ)) atTop (nhds 1) := by
      have hadd : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_k
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
    have h2_base : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
    have h2 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      h2_base.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun k : ℕ ↦ Real.log (Real.log 2) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := ((h1.mul h2).add h3).div_const (c * Real.log 2)
    rw [mul_zero, add_zero, zero_div] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Real.log_mul hk1_ne hlog2_ne]
    field_simp [hk_ne, hk1_ne]
  have h_tot :=
    (tendsto_gamma1_div_gamma2_pow_two_succ_atTop_zero hc).add (h_log_fac.mul h_log_div_k)
  rw [mul_zero, add_zero] at h_tot
  refine h_tot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have harg1 : (((k : ℝ) + 1) / c) ≠ 0 := div_ne_zero hk1_ne hc_ne
  have harg2 : ((k : ℝ) * Real.log 2 / ((k : ℝ) + 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hk_ne hlog2_ne) hk1_ne
  have harg_eq : (((k : ℝ) + 1) / c) * ((k : ℝ) * Real.log 2 / ((k : ℝ) + 1)) =
      (k : ℝ) * Real.log 2 / c := by
    field_simp [hk1_ne]
  have hlog_split : Real.log ((k : ℝ) * Real.log 2 / c) =
      Real.log (((k : ℝ) + 1) / c) + Real.log ((k : ℝ) * Real.log 2 / ((k : ℝ) + 1)) := by
    rw [← harg_eq, Real.log_mul harg1 harg2]
  have hlog_pow : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hll_pos : 0 < Real.log (((k : ℝ) + 1) * Real.log 2) := by
    have hexp1_lt8 : Real.exp 1 < 8 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      have h := mul_lt_mul'' exp_half_lt_two exp_half_lt_two
        (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      linarith
    have h1_lt : (1 : ℝ) < ((k : ℝ) + 1) * Real.log 2 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 8 := Real.log_lt_log (Real.exp_pos 1) hexp1_lt8
        _ = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        _ ≤ ((k : ℝ) + 1) * Real.log 2 := mul_le_mul_of_nonneg_right hk3 (le_of_lt hlog2_pos)
    exact Real.log_pos h1_lt
  have hll_ne : Real.log (((k : ℝ) + 1) * Real.log 2) ≠ 0 := ne_of_gt hll_pos
  rw [gamma1Comparison_pow_two_succ, gamma2Comparison_pow_two_succ, hlog_split, hlog_pow]
  field_simp [hc_ne, hlog2_ne, hk_ne, hll_ne]

/-- Bit-normalized **Remark 9** (`rem:If--is`) paired with Theorem 3 (`thm:gamma1`, line 598):
converting Theorem 3's nat-measured efficiency $c \ln\bigl(\frac{k \ln 2}{c}\bigr)$ to bits via
division by $\ln 2$ gives $\frac{c \ln((k \ln 2)/c) / \ln 2}{\gamma_2(2^{k+1})} \to 0$ as
$k \to \infty$, so both $\gamma_1$ and $\gamma_2$ are measured in bits. -/
theorem tendsto_gamma1_bits_div_gamma2_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      (c * Real.log ((k : ℝ) * Real.log 2 / c) / Real.log 2) /
        gamma2Comparison c ((2 : ℝ) ^ (k + 1)))
      atTop (nhds 0) := by
  have h := (tendsto_gamma1_nats_div_gamma2_atTop_zero hc).div_const (Real.log 2)
  rw [zero_div] at h
  exact h.congr fun k ↦ div_right_comm _ _ _

/-- **Remark 9** (`rem:If--is`, lines 716–717): for any $c > 0$, the load-balancing modulation code
eventually strictly outperforms the self-randomized modulation code ($\gamma_1(n) < \gamma_2(n)$
for all sufficiently large $n$). -/
theorem eventually_gamma1_lt_gamma2 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, gamma1Comparison c (n : ℝ) < gamma2Comparison c (n : ℝ) := by
  have hlim := (tendsto_gamma1_div_gamma2_atTop_zero hc).eventually (gt_mem_nhds zero_lt_one)
  have hll : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  filter_upwards [hlim, hll, eventually_gt_atTop 2] with n hratio hlog1 hn2
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hhalf_gt1 : (1 : ℝ) < (n : ℝ) / 2 := by linarith
  have hlogb_pos : 0 < Real.logb 2 ((n : ℝ) / 2) := Real.logb_pos (by norm_num) hhalf_gt1
  have hg2_pos : 0 < gamma2Comparison c (n : ℝ) := by unfold gamma2Comparison; positivity
  exact (div_lt_one hg2_pos).mp hratio

end Papers.arxiv_0910_2005
