module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Hirsch, Dmitry Itsykson, "On
   optimal heuristic randomized semidecision procedures, with application to proof complexity",
   arXiv:0908.2707, https://arxiv.org/abs/0908.2707. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.Repeat
public import Papers.arxiv_0908_2707.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_0908_2707.Chernoff
import Papers.arxiv_0908_2707.MachineTools

/-!
# Testing and Certification Subroutines (`Test` and `Certify`)

This module formalizes the `Test` and `Certify` procedures of Section 3 of `arXiv:0908.2707`
(`hirsch.tex:586-713`), along with monotonicity of product Bernoulli probabilities:

* `pi_bool_toOuterMeasure_mono`, `pi_bool_toOuterMeasure_antitone`: stochastic dominance on
  `PMF.pi` over `Fin m → Bool`.
* `testProg`, `testProg_reject_lt`, `testProg_accept_lt`, `testProg_accept_antitone`:
  abstract `Test` subroutine and Lemma 3.5 (`hirsch.tex:601-616`).
* `certifyProg`, `certifyProg_reject_lt`, `certifyProg_accept_lt`,
  `certifyProg_accept_antitone`: abstract `Certify` subroutine and Lemma 3.6
  (`hirsch.tex:637-713`).
* `testRandTM`, `certifyRandTM`, `lem_test`, `lem_certify`: instantiations on a `RandTM` and a
  `DistProvingProblem`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped BigOperators ENNReal

/-! ### Stochastic dominance for products of Bernoulli distributions -/

private theorem bool_pmf_sum_eq_one (q : PMF Bool) : q true + q false = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  exact h

private theorem bool_pmf_linear_mono {q₁ q₂ : PMF Bool} (hq : q₁ true ≤ q₂ true)
    {a b : ℝ≥0∞} (hab : a ≤ b) :
    q₁ true * b + q₁ false * a ≤ q₂ true * b + q₂ false * a := by
  have hrewrite (q : PMF Bool) : q true * b + q false * a = a + q true * (b - a) := by
    calc q true * b + q false * a
        = q true * (a + (b - a)) + q false * a := by rw [add_tsub_cancel_of_le hab]
      _ = q true * a + q true * (b - a) + q false * a := by rw [mul_add]
      _ = (q true + q false) * a + q true * (b - a) := by rw [add_mul]; ac_rfl
      _ = a + q true * (b - a) := by rw [bool_pmf_sum_eq_one q, one_mul]
  rw [hrewrite q₁, hrewrite q₂]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq zero_le)

private theorem pi_fin_succ {m : ℕ} (p : Fin (m + 1) → PMF Bool) :
    PMF.pi p = (p 0).bind fun b =>
      (PMF.pi (fun i : Fin m => p i.succ)).map (Fin.cons (α := fun _ => Bool) b) := by
  ext v
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.pi_apply, Fin.prod_univ_succ]
  have hcons (b : Bool) :
      ((PMF.pi (fun i : Fin m => p i.succ)).map (Fin.cons (α := fun _ => Bool) b)) v =
        if v 0 = b then PMF.pi (fun i : Fin m => p i.succ) (Fin.tail v) else 0 := by
    rw [PMF.map_apply]
    by_cases h : v 0 = b
    · rw [ite_eq_left h]
      have heq (u : Fin m → Bool) :
          (v = Fin.cons (α := fun _ => Bool) b u) ↔ u = Fin.tail v := by
        constructor
        · intro hv; ext j; simpa [Fin.tail] using congrFun hv.symm j.succ
        · intro hu; subst hu; rw [← h]; exact (Fin.cons_self_tail v).symm
      simp_rw [heq]
      rw [tsum_ite_eq]
    · rw [ite_eq_right h]
      refine tsum_eq_zero_iff.mpr fun u => ?_
      have hne : v ≠ Fin.cons (α := fun _ => Bool) b u := fun hv =>
        h (by simpa using congrFun hv 0)
      rw [ite_eq_right hne]
  rw [hcons true, hcons false]
  cases hv0 : v 0 <;> simp [Fin.tail, PMF.pi_apply]

/-- Stochastic dominance for upward-closed events under product Bernoulli distributions. -/
theorem pi_bool_toOuterMeasure_mono : ∀ {m : ℕ} {p₁ p₂ : Fin m → PMF Bool},
    (∀ i, p₁ i true ≤ p₂ i true) →
    ∀ {s : Set (Fin m → Bool)}, (∀ u v, u ≤ v → u ∈ s → v ∈ s) →
      (PMF.pi p₁).toOuterMeasure s ≤ (PMF.pi p₂).toOuterMeasure s
  | 0, p₁, p₂, _, s, _ => by
    have hpi : PMF.pi p₁ = PMF.pi p₂ := by
      ext v
      simp [PMF.pi_apply]
    rw [hpi]
  | m + 1, p₁, p₂, hp, s, hs => by
    rw [pi_fin_succ, pi_fin_succ, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [PMF.toOuterMeasure_map_apply]
    let fc (b : Bool) : (Fin m → Bool) → Fin (m + 1) → Bool := Fin.cons (α := fun _ => Bool) b
    have hup (b : Bool) : ∀ u v : Fin m → Bool, u ≤ v → u ∈ fc b ⁻¹' s →
        v ∈ fc b ⁻¹' s := by
      intro u v huv hu
      refine hs (fc b u) (fc b v) ?_ hu
      intro i
      refine Fin.cases (by simp [fc]) (fun j => by simpa [fc] using huv j) i
    have htail (b : Bool) :
        (PMF.pi (fun i : Fin m => p₁ i.succ)).toOuterMeasure (fc b ⁻¹' s) ≤
          (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc b ⁻¹' s) :=
      pi_bool_toOuterMeasure_mono (fun i => hp i.succ) (hup b)
    have hft : (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc false ⁻¹' s) ≤
        (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc true ⁻¹' s) := by
      refine MeasureTheory.measure_mono fun u hu => ?_
      refine hs (fc false u) (fc true u) ?_ hu
      intro i
      refine Fin.cases (by simp [fc]) (fun j => by simp [fc]) i
    calc p₁ 0 true * (PMF.pi (fun i : Fin m => p₁ i.succ)).toOuterMeasure (fc true ⁻¹' s) +
          p₁ 0 false * (PMF.pi (fun i : Fin m => p₁ i.succ)).toOuterMeasure (fc false ⁻¹' s)
        ≤ p₁ 0 true * (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc true ⁻¹' s) +
          p₁ 0 false * (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc false ⁻¹' s) :=
          add_le_add (mul_le_mul_of_nonneg_left (htail true) zero_le)
            (mul_le_mul_of_nonneg_left (htail false) zero_le)
      _ ≤ p₂ 0 true * (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc true ⁻¹' s) +
          p₂ 0 false * (PMF.pi (fun i : Fin m => p₂ i.succ)).toOuterMeasure (fc false ⁻¹' s) :=
          bool_pmf_linear_mono (hp 0) hft

/-- Stochastic dominance for downward-closed events under product Bernoulli distributions. -/
theorem pi_bool_toOuterMeasure_antitone {m : ℕ} {p₁ p₂ : Fin m → PMF Bool}
    (hp : ∀ i, p₁ i true ≤ p₂ i true) {s : Set (Fin m → Bool)}
    (hs : ∀ u v, u ≤ v → v ∈ s → u ∈ s) :
    (PMF.pi p₂).toOuterMeasure s ≤ (PMF.pi p₁).toOuterMeasure s := by
  have hcomp : ∀ u v : Fin m → Bool, u ≤ v → u ∈ sᶜ → v ∈ sᶜ :=
    fun u v huv hu hv => hu (hs u v huv hv)
  have hle := pi_bool_toOuterMeasure_mono hp hcomp
  have hsum (p : Fin m → PMF Bool) :
      (PMF.pi p).toOuterMeasure s + (PMF.pi p).toOuterMeasure sᶜ = 1 :=
    PMF.toOuterMeasure_add_compl_ennreal _ _
  have hadd : (PMF.pi p₂).toOuterMeasure s + (PMF.pi p₁).toOuterMeasure sᶜ ≤
      (PMF.pi p₁).toOuterMeasure s + (PMF.pi p₁).toOuterMeasure sᶜ := by
    rw [hsum p₁]
    calc (PMF.pi p₂).toOuterMeasure s + (PMF.pi p₁).toOuterMeasure sᶜ
        ≤ (PMF.pi p₂).toOuterMeasure s + (PMF.pi p₂).toOuterMeasure sᶜ := add_le_add le_rfl hle
      _ = 1 := hsum p₂
  exact ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)) hadd

/-! ### Abstract `Test` subroutine and Lemma 3.5 (`hirsch.tex:592-616`) -/

/-- Abstract `Test` procedure (`hirsch.tex:592-599`): runs `trial` independently `l` times and
accepts (`true`) iff the number of `true` outcomes is strictly less than `l / f`
(`count * f < l`), and rejects (`false`) otherwise. -/
@[expose] def testProg (l f : ℕ) (trial : ProbComp Bool) : ProbComp Bool :=
  OracleComp.testProbabilityLT l 1 f trial

private theorem nat_sum_toNat_eq_real_sum {m : ℕ} (v : Fin m → Bool) :
    ((∑ i : Fin m, (v i).toNat : ℕ) : ℝ) = ∑ i : Fin m, if v i then (1 : ℝ) else 0 := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp

/-- Exact rejection probability of `testProg` as a `PMF.pi` event. -/
theorem eval_testProg_false (l f : ℕ) (trial : ProbComp Bool) :
    ProbComp.eval (testProg l f trial) false =
      (PMF.pi fun _ : Fin l => ProbComp.eval trial).toOuterMeasure
        {v | l ≤ (∑ i : Fin l, (v i).toNat) * f} := by
  unfold testProg OracleComp.testProbabilityLT
  rw [ProbComp.eval_map, ProbComp.eval_countTrue, PMF.map_comp]
  have hsing : ((PMF.pi fun _ : Fin l => ProbComp.eval trial).map
      ((fun successes => decide (successes * f < l * 1)) ∘ fun v => ∑ i : Fin l, (v i).toNat))
      false =
      ((PMF.pi fun _ : Fin l => ProbComp.eval trial).map
        ((fun successes => decide (successes * f < l * 1)) ∘
          fun v => ∑ i : Fin l, (v i).toNat)).toOuterMeasure {false} := by
    simp
  rw [hsing, PMF.toOuterMeasure_map_apply]
  congr 1
  ext v
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, decide_eq_false_iff_not,
    Nat.mul_one, not_lt, Set.mem_ofPred_eq]

/-- Exact acceptance probability of `testProg` as a `PMF.pi` event. -/
theorem eval_testProg_true (l f : ℕ) (trial : ProbComp Bool) :
    ProbComp.eval (testProg l f trial) true =
      (PMF.pi fun _ : Fin l => ProbComp.eval trial).toOuterMeasure
        {v | (∑ i : Fin l, (v i).toNat) * f < l} := by
  unfold testProg OracleComp.testProbabilityLT
  rw [ProbComp.eval_map, ProbComp.eval_countTrue, PMF.map_comp]
  have hsing : ((PMF.pi fun _ : Fin l => ProbComp.eval trial).map
      ((fun successes => decide (successes * f < l * 1)) ∘ fun v => ∑ i : Fin l, (v i).toNat))
      true =
      ((PMF.pi fun _ : Fin l => ProbComp.eval trial).map
        ((fun successes => decide (successes * f < l * 1)) ∘
          fun v => ∑ i : Fin l, (v i).toNat)).toOuterMeasure {true} := by
    simp
  rw [hsing, PMF.toOuterMeasure_map_apply]
  congr 1
  ext v
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, decide_eq_true_eq,
    Nat.mul_one, Set.mem_ofPred_eq]

/-- `testProg` acceptance probability is antitone in the underlying trial's acceptance
probability. -/
theorem testProg_accept_antitone (l f : ℕ) {trial₁ trial₂ : ProbComp Bool}
    (hle : ProbComp.eval trial₁ true ≤ ProbComp.eval trial₂ true) :
    ProbComp.eval (testProg l f trial₂) true ≤ ProbComp.eval (testProg l f trial₁) true := by
  rw [eval_testProg_true, eval_testProg_true]
  refine pi_bool_toOuterMeasure_antitone (fun _ => hle) fun u v huv hv => ?_
  have hsum : ∑ i : Fin l, (u i).toNat ≤ ∑ i : Fin l, (v i).toNat := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := huv i
    cases hu : u i <;> cases hv' : v i
    · simp
    · simp
    · rw [hu, hv'] at hi; exact Bool.noConfusion (hi rfl)
    · simp
  exact Set.mem_ofPred_eq.mpr (lt_of_le_of_lt (Nat.mul_le_mul_right f hsum)
    (Set.mem_ofPred_eq.mp hv))

/-- **Lemma 3.5 (1)** (`hirsch.tex:604-607`): if `Pr[trial = true] < 1 / (1.01 * f)`, then
`testProg l f trial` rejects with probability strictly less than `exp (-l / (30300 * f))`. -/
theorem testProg_reject_lt {l f : ℕ} (hl : 0 < l) (hf : 0 < f) (trial : ProbComp Bool)
    (h : (ProbComp.eval trial true).toReal < 1 / ((101 / 100 : ℝ) * (f : ℝ))) :
    (ProbComp.eval (testProg l f trial) false).toReal <
      Real.exp (-(l : ℝ) / (30300 * (f : ℝ))) := by
  rw [eval_testProg_false]
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hset : {v : Fin l → Bool | l ≤ (∑ i : Fin l, (v i).toNat) * f} =
      {v : Fin l → Bool | (l : ℝ) / (f : ℝ) ≤ ∑ i : Fin l, if v i then (1 : ℝ) else 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, ← nat_sum_toNat_eq_real_sum, div_le_iff₀ hf_pos]
    exact_mod_cast Iff.rfl
  rw [hset]
  exact test_reject_lt hl hf_pos (ProbComp.eval trial) h

/-- **Lemma 3.5 (2)** (`hirsch.tex:609-611`): if `1 / (0.99 * f) < Pr[trial = true]`, then
`testProg l f trial` accepts with probability strictly less than `exp (-l / (20000 * f))`. -/
theorem testProg_accept_lt {l f : ℕ} (hl : 0 < l) (hf : 0 < f) (trial : ProbComp Bool)
    (h : 1 / ((99 / 100 : ℝ) * (f : ℝ)) < (ProbComp.eval trial true).toReal) :
    (ProbComp.eval (testProg l f trial) true).toReal <
      Real.exp (-(l : ℝ) / (20000 * (f : ℝ))) := by
  rw [eval_testProg_true]
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hset : {v : Fin l → Bool | (∑ i : Fin l, (v i).toNat) * f < l} =
      {v : Fin l → Bool | ∑ i : Fin l, (if v i then (1 : ℝ) else 0) < (l : ℝ) / (f : ℝ)} := by
    ext v
    simp only [Set.mem_ofPred_eq, ← nat_sum_toNat_eq_real_sum, lt_div_iff₀ hf_pos]
    exact_mod_cast Iff.rfl
  rw [hset]
  exact test_accept_lt hl hf_pos (ProbComp.eval trial) h

/-! ### Abstract `Certify` subroutine and Lemma 3.6 (`hirsch.tex:626-713`) -/

/-- Abstract `Certify` procedure (`hirsch.tex:626-634`): takes `k` independent samples from
`sample`, runs `testProg l f (trial x)` on each, and accepts (`true`) iff fewer than `k / (2 d')`
samples are rejected (`rejects * (2 * d') < k`). -/
@[expose] def certifyProg (sample : ProbComp (List Bool)) (trial : List Bool → ProbComp Bool)
    (d' k l f : ℕ) : ProbComp Bool :=
  OracleComp.testProbabilityLT k 1 (2 * d') (do
    let x ← sample
    let acc ← testProg l f (trial x)
    return !acc)

private theorem pi_coord_toOuterMeasure {k : ℕ} {α : Type*} [Finite α]
    (q : PMF α) (s : Set α) (i : Fin k) :
    (PMF.pi fun _ : Fin k => q).toOuterMeasure {v | v i ∈ s} = q.toOuterMeasure s := by
  have hproj : (PMF.pi fun _ : Fin k => q).map (fun v : Fin k → α => v i) = q :=
    PMF.pi_map_eval (fun _ : Fin k => q) i
  conv_rhs => rw [← hproj]
  rw [PMF.toOuterMeasure_map_apply]
  rfl

private theorem pi_map_fst_eq {k : ℕ} {α β : Type*} [Finite α] [Finite β] (q : PMF (α × β)) :
    (PMF.pi fun _ : Fin k => q).map (fun v : Fin k → α × β => fun i => (v i).1) =
      PMF.pi fun _ : Fin k => q.map Prod.fst := by
  simpa [Function.comp_def] using (PMF.pi_map (fun _ : Fin k => q) (fun _ => Prod.fst)).symm

private theorem pi_map_snd_eq {k : ℕ} {α β : Type*} [Finite α] [Finite β] (q : PMF (α × β)) :
    (PMF.pi fun _ : Fin k => q).map (fun v : Fin k → α × β => fun i => (v i).2) =
      PMF.pi fun _ : Fin k => q.map Prod.snd := by
  simpa [Function.comp_def] using (PMF.pi_map (fun _ : Fin k => q) (fun _ => Prod.snd)).symm

private theorem tsum_mul_lt_of_forall_lt {α : Type*} (D : PMF α) (S : Set α)
    [DecidablePred (· ∈ S)] (g : α → ℝ≥0∞)
    {c : ℝ} (hc_pos : 0 < c) (hg : ∀ x ∈ S, x ∈ D.support → (g x).toReal < c)
    (hg_le : ∀ x, g x ≤ 1) :
    (∑' x, if x ∈ S then D x * g x else 0).toReal < c := by
  classical
  by_cases hD : D.toOuterMeasure S = 0
  · have hzero : (∑' x, if x ∈ S then D x * g x else 0) = 0 := by
      refine tsum_eq_zero_iff.mpr fun x => ?_
      split_ifs with hx
      · have hDx : D x = 0 := by
          have hle : D x ≤ D.toOuterMeasure S := by
            rw [← PMF.toOuterMeasure_apply_singleton]
            exact D.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hx)
          exact le_antisymm (hD ▸ hle) zero_le
        rw [hDx, zero_mul]
      · rfl
    rw [hzero, ENNReal.toReal_zero]
    exact hc_pos
  · have hne : ∃ x ∈ S, x ∈ D.support := by
      by_contra hall
      push Not at hall
      apply hD
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, (PMF.apply_eq_zero_iff D x).mpr (hall x hx)]
      · rw [Set.indicator_of_notMem hx]
    obtain ⟨x₀, hx₀S, hx₀sup⟩ := hne
    have hDx₀_pos : 0 < D x₀ := pos_iff_ne_zero.mpr ((PMF.mem_support_iff D x₀).mp hx₀sup)
    have hDx₀_ne : D x₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one D x₀)
    have hgx₀_lt : g x₀ < ENNReal.ofReal c := by
      have hne' : g x₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le x₀)
      rw [← ENNReal.ofReal_toReal hne']
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (hg x₀ hx₀S hx₀sup)
    have hterm_le (x : α) :
        (if x ∈ S then D x * g x else 0) ≤ if x ∈ S then D x * ENNReal.ofReal c else 0 := by
      split_ifs with hx
      · by_cases hsup : x ∈ D.support
        · have hne' : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le x)
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_toReal hne']
          exact ENNReal.ofReal_le_ofReal (hg x hx hsup).le
        · rw [(PMF.apply_eq_zero_iff D x).mpr hsup, zero_mul, zero_mul]
      · exact le_rfl
    have hstrict_term : (if x₀ ∈ S then D x₀ * g x₀ else 0) <
        if x₀ ∈ S then D x₀ * ENNReal.ofReal c else 0 := by
      rw [ite_eq_left hx₀S, ite_eq_left hx₀S]
      exact ENNReal.mul_lt_mul_right hDx₀_pos.ne' hDx₀_ne hgx₀_lt
    have hrhs_le : (∑' x, if x ∈ S then D x * ENNReal.ofReal c else 0) ≤ ENNReal.ofReal c := by
      calc (∑' x, if x ∈ S then D x * ENNReal.ofReal c else 0)
          = ∑' x, S.indicator D x * ENNReal.ofReal c := by
            refine tsum_congr fun x => ?_
            by_cases hx : x ∈ S <;> simp [hx]
        _ = D.toOuterMeasure S * ENNReal.ofReal c := by
            rw [ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
        _ ≤ 1 * ENNReal.ofReal c :=
            mul_le_mul_of_nonneg_right (PMF.toOuterMeasure_le_one D S) zero_le
        _ = ENNReal.ofReal c := one_mul _
    have hsum_ne_top : (∑' x, if x ∈ S then D x * ENNReal.ofReal c else 0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrhs_le
    have hsum_lt : (∑' x, if x ∈ S then D x * g x else 0) <
        ∑' x, if x ∈ S then D x * ENNReal.ofReal c else 0 := by
      rw [tsum_eq_add_tsum_ite x₀ (f := fun x => if x ∈ S then D x * g x else 0),
        tsum_eq_add_tsum_ite x₀ (f := fun x => if x ∈ S then D x * ENNReal.ofReal c else 0)]
      have hrest_le : (∑' x, if x = x₀ then (0 : ℝ≥0∞) else if x ∈ S then D x * g x else 0) ≤
          ∑' x, if x = x₀ then (0 : ℝ≥0∞) else if x ∈ S then D x * ENNReal.ofReal c else 0 :=
        tsum_le_tsum fun x => by
          by_cases hx : x = x₀
          · simp [hx]
          · simp only [hx, ↓reduceIte]; exact hterm_le x
      have hrest_ne : (∑' x, if x = x₀ then (0 : ℝ≥0∞) else
          if x ∈ S then D x * ENNReal.ofReal c else 0) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hsum_ne_top ?_
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x = x₀
        · simp [hx]
        · simp only [hx, ↓reduceIte, le_rfl]
      exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hrest_ne hrest_le)
        hstrict_term hrest_le
    have hlt_c : (∑' x, if x ∈ S then D x * g x else 0) < ENNReal.ofReal c :=
      hsum_lt.trans_le hrhs_le
    rw [← ENNReal.toReal_ofReal hc_pos.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_c

/-- **Lemma 3.6 (1)** (`hirsch.tex:644-650`): if `trial` has acceptance probability exceeding
`1 / (1.011 * f)` on a `sample`-set of measure `< 1 / (4 * d')`, then `certifyProg` rejects with
probability strictly less than `exp (-k / (12 * d')) + k * exp (-l / (30300 * f))`. -/
theorem certifyProg_reject_lt (sample : ProbComp (List Bool)) (trial : List Bool → ProbComp Bool)
    {d' k l f : ℕ} (hd' : 0 < d') (hk : 0 < k) (hl : 0 < l) (hf : 0 < f)
    (hcorr : ((ProbComp.eval sample).toOuterMeasure
        {x | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) < (ProbComp.eval (trial x) true).toReal}).toReal <
      1 / (4 * (d' : ℝ))) :
    (ProbComp.eval (certifyProg sample trial d' k l f) false).toReal <
      Real.exp (-(k : ℝ) / (12 * (d' : ℝ))) +
        (k : ℝ) * Real.exp (-(l : ℝ) / (30300 * (f : ℝ))) := by
  classical
  let Δ : Set (List Bool) :=
    {x | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) < (ProbComp.eval (trial x) true).toReal}
  let pairProg : ProbComp (Bool × Bool) := do
    let x ← sample
    let acc ← testProg l f (trial x)
    return (decide (x ∈ Δ), !acc)
  let q₂ : PMF (Bool × Bool) := ProbComp.eval pairProg
  have hsnd : q₂.map Prod.snd =
      ProbComp.eval (do let x ← sample; let acc ← testProg l f (trial x); return !acc) := by
    simp only [q₂, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hfst_true : q₂.map Prod.fst true = (ProbComp.eval sample).toOuterMeasure Δ := by
    simp only [q₂, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    have hconst : (ProbComp.eval (testProg l f (trial x))).bind
        (fun _ => PMF.pure (decide (x ∈ Δ))) = PMF.pure (decide (x ∈ Δ)) := PMF.bind_const _ _
    rw [hconst, PMF.pure_apply]
    by_cases hx : x ∈ Δ
    · simp [hx]
    · simp [hx]
  have hfalse_true : q₂ (false, true) =
      ∑' x, if x ∉ Δ then (ProbComp.eval sample) x * ProbComp.eval (testProg l f (trial x)) false
        else 0 := by
    simp only [q₂, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ Δ
    · rw [ite_eq_right (not_not.mpr hx)]
      have hz : (∑' a : Bool, ProbComp.eval (testProg l f (trial x)) a *
          PMF.pure (decide (x ∈ Δ), !a) (false, true)) = 0 := by
        refine tsum_eq_zero_iff.mpr fun a => ?_
        simp [hx, PMF.pure_apply]
      rw [hz, mul_zero]
    · rw [ite_eq_left hx, tsum_fintype, Fintype.sum_bool]
      simp [hx, PMF.pure_apply]
  -- Express `certifyProg` rejection as a `PMF.pi` event on `q₂`.
  have hcert_eq : ProbComp.eval (certifyProg sample trial d' k l f) false =
      (PMF.pi fun _ : Fin k => q₂).toOuterMeasure
        {v | k ≤ (∑ i : Fin k, (v i).2.toNat) * (2 * d')} := by
    unfold certifyProg OracleComp.testProbabilityLT
    rw [ProbComp.eval_map, ProbComp.eval_countTrue, ← hsnd, ← pi_map_snd_eq, PMF.map_comp,
      PMF.map_comp]
    have hsing : ((PMF.pi fun _ : Fin k => q₂).map
        (((fun successes => decide (successes * (2 * d') < k * 1)) ∘
          fun w => ∑ i : Fin k, (w i).toNat) ∘ fun v i => (v i).2)) false =
        ((PMF.pi fun _ : Fin k => q₂).map
          (((fun successes => decide (successes * (2 * d') < k * 1)) ∘
            fun w => ∑ i : Fin k, (w i).toNat) ∘ fun v i => (v i).2)).toOuterMeasure {false} := by
      simp
    rw [hsing, PMF.toOuterMeasure_map_apply]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
      decide_eq_false_iff_not, Nat.mul_one, not_lt, Set.mem_ofPred_eq]
  -- Unconditional event inclusion: `{∑ b_i ≥ k/(2d')} ⊆ (⋃ i, E_i) ∪ {∑ g_i ≥ k/(2d')}`.
  let E : Fin k → Set (Fin k → Bool × Bool) := fun i => {v | v i = (false, true)}
  let B : Set (Fin k → Bool × Bool) := {v | k ≤ (∑ i : Fin k, (v i).1.toNat) * (2 * d')}
  have hsub : {v : Fin k → Bool × Bool | k ≤ (∑ i : Fin k, (v i).2.toNat) * (2 * d')} ⊆
      (⋃ i : Fin k, E i) ∪ B := by
    intro v hv
    by_cases hE : ∃ i : Fin k, v i = (false, true)
    · exact Or.inl (Set.mem_iUnion.mpr hE)
    · right
      push Not at hE
      have hle : ∑ i : Fin k, (v i).2.toNat ≤ ∑ i : Fin k, (v i).1.toNat := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hE i
        rcases hvi : v i with ⟨a, b⟩
        cases a <;> cases b <;> simp_all
      exact (Set.mem_ofPred_eq.mp hv).trans (Nat.mul_le_mul_right (2 * d') hle)
  have hmeas_le : (ProbComp.eval (certifyProg sample trial d' k l f) false).toReal ≤
      ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure B).toReal +
        ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal := by
    rw [hcert_eq]
    have h1 : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure
        {v | k ≤ (∑ i : Fin k, (v i).2.toNat) * (2 * d')}).toReal ≤
        ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure ((⋃ i : Fin k, E i) ∪ B)).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    have h2 : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure ((⋃ i : Fin k, E i) ∪ B)).toReal ≤
        ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (⋃ i : Fin k, E i)).toReal +
          ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure B).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
    have h3 : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (⋃ i : Fin k, E i)).toReal ≤
        ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal := by
      have heq_u : (⋃ i ∈ (Finset.univ : Finset (Fin k)), E i) = ⋃ i : Fin k, E i := by simp
      rw [← heq_u]
      exact PMF.toOuterMeasure_toReal_biUnion_finset_le _ Finset.univ E
    linarith
  -- Bound the `B` term by `certify_upper_lt`.
  have hB_lt : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure B).toReal <
      Real.exp (-(k : ℝ) / (12 * (d' : ℝ))) := by
    have hmap : (PMF.pi fun _ : Fin k => q₂).toOuterMeasure B =
        (PMF.pi fun _ : Fin k => q₂.map Prod.fst).toOuterMeasure
          {w | (k : ℝ) / (2 * (d' : ℝ)) ≤ ∑ i : Fin k, if w i then (1 : ℝ) else 0} := by
      rw [← pi_map_fst_eq, PMF.toOuterMeasure_map_apply]
      congr 1
      ext v
      have hd'_pos : (0 : ℝ) < 2 * (d' : ℝ) := by positivity
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, ← nat_sum_toNat_eq_real_sum,
        div_le_iff₀ hd'_pos]
      exact_mod_cast Iff.rfl
    rw [hmap]
    refine certify_upper_lt hk hd' (q₂.map Prod.fst) ?_
    rw [hfst_true]
    exact hcorr
  -- Bound each `E i` term by `exp (-l / (30300 * f))`.
  have hE_lt (i : Fin k) : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal <
      Real.exp (-(l : ℝ) / (30300 * (f : ℝ))) := by
    have hcoord : (PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i) = q₂ (false, true) := by
      simpa [E, PMF.toOuterMeasure_apply_singleton] using
        pi_coord_toOuterMeasure q₂ {(false, true)} i
    rw [hcoord, hfalse_true]
    refine tsum_mul_lt_of_forall_lt (ProbComp.eval sample) Δᶜ
      (fun x => ProbComp.eval (testProg l f (trial x)) false) (Real.exp_pos _) (fun x hx _ => ?_)
      (fun x => PMF.coe_le_one _ _)
    have hle : (ProbComp.eval (trial x) true).toReal ≤ 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) :=
      not_lt.mp hx
    have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
    have hstrict : 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) < 1 / ((101 / 100 : ℝ) * (f : ℝ)) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    exact testProg_reject_lt hl hf (trial x) (hle.trans_lt hstrict)
  have hsum_E : ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal <
      (k : ℝ) * Real.exp (-(l : ℝ) / (30300 * (f : ℝ))) := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal
        < ∑ _i : Fin k, Real.exp (-(l : ℝ) / (30300 * (f : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ => hE_lt i
      _ = (k : ℝ) * Real.exp (-(l : ℝ) / (30300 * (f : ℝ))) := by simp
  linarith

/-- **Lemma 3.6 (2)** (`hirsch.tex:652-661`): if `trial` has acceptance probability exceeding
`1 / (0.99 * f)` on a `sample`-set of measure at least `1 / d'`, then `certifyProg` accepts with
probability strictly less than `exp (-k / (8 * d')) + k * exp (-l / (20000 * f))`. -/
theorem certifyProg_accept_lt (sample : ProbComp (List Bool)) (trial : List Bool → ProbComp Bool)
    {d' k l f : ℕ} (hd' : 0 < d') (hk : 0 < k) (hl : 0 < l) (hf : 0 < f)
    (hbad : 1 / (d' : ℝ) ≤ ((ProbComp.eval sample).toOuterMeasure
        {x | 1 / ((99 / 100 : ℝ) * (f : ℝ)) < (ProbComp.eval (trial x) true).toReal}).toReal) :
    (ProbComp.eval (certifyProg sample trial d' k l f) true).toReal <
      Real.exp (-(k : ℝ) / (8 * (d' : ℝ))) +
        (k : ℝ) * Real.exp (-(l : ℝ) / (20000 * (f : ℝ))) := by
  classical
  let Δ : Set (List Bool) :=
    {x | 1 / ((99 / 100 : ℝ) * (f : ℝ)) < (ProbComp.eval (trial x) true).toReal}
  let pairProg : ProbComp (Bool × Bool) := do
    let x ← sample
    let acc ← testProg l f (trial x)
    return (decide (x ∈ Δ), !acc)
  let q₂ : PMF (Bool × Bool) := ProbComp.eval pairProg
  have hsnd : q₂.map Prod.snd =
      ProbComp.eval (do let x ← sample; let acc ← testProg l f (trial x); return !acc) := by
    simp only [q₂, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hfst_true : q₂.map Prod.fst true = (ProbComp.eval sample).toOuterMeasure Δ := by
    simp only [q₂, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    have hconst : (ProbComp.eval (testProg l f (trial x))).bind
        (fun _ => PMF.pure (decide (x ∈ Δ))) = PMF.pure (decide (x ∈ Δ)) := PMF.bind_const _ _
    rw [hconst, PMF.pure_apply]
    by_cases hx : x ∈ Δ <;> simp [hx]
  have htrue_false : q₂ (true, false) =
      ∑' x, if x ∈ Δ then (ProbComp.eval sample) x * ProbComp.eval (testProg l f (trial x)) true
        else 0 := by
    simp only [q₂, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ Δ
    · rw [ite_eq_left hx, tsum_fintype, Fintype.sum_bool]
      simp [hx, PMF.pure_apply]
    · rw [ite_eq_right hx]
      have hz : (∑' a : Bool, ProbComp.eval (testProg l f (trial x)) a *
          PMF.pure (decide (x ∈ Δ), !a) (true, false)) = 0 := by
        refine tsum_eq_zero_iff.mpr fun a => ?_
        simp [hx, PMF.pure_apply]
      rw [hz, mul_zero]
  have hcert_eq : ProbComp.eval (certifyProg sample trial d' k l f) true =
      (PMF.pi fun _ : Fin k => q₂).toOuterMeasure
        {v | (∑ i : Fin k, (v i).2.toNat) * (2 * d') < k} := by
    unfold certifyProg OracleComp.testProbabilityLT
    rw [ProbComp.eval_map, ProbComp.eval_countTrue, ← hsnd, ← pi_map_snd_eq, PMF.map_comp,
      PMF.map_comp]
    have hsing : ((PMF.pi fun _ : Fin k => q₂).map
        (((fun successes => decide (successes * (2 * d') < k * 1)) ∘
          fun w => ∑ i : Fin k, (w i).toNat) ∘ fun v i => (v i).2)) true =
        ((PMF.pi fun _ : Fin k => q₂).map
          (((fun successes => decide (successes * (2 * d') < k * 1)) ∘
            fun w => ∑ i : Fin k, (w i).toNat) ∘ fun v i => (v i).2)).toOuterMeasure {true} := by
      simp
    rw [hsing, PMF.toOuterMeasure_map_apply]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
      decide_eq_true_eq, Nat.mul_one, Set.mem_ofPred_eq]
  let E : Fin k → Set (Fin k → Bool × Bool) := fun i => {v | v i = (true, false)}
  let B : Set (Fin k → Bool × Bool) := {v | (∑ i : Fin k, (v i).1.toNat) * (2 * d') < k}
  have hsub : {v : Fin k → Bool × Bool | (∑ i : Fin k, (v i).2.toNat) * (2 * d') < k} ⊆
      (⋃ i : Fin k, E i) ∪ B := by
    intro v hv
    by_cases hE : ∃ i : Fin k, v i = (true, false)
    · exact Or.inl (Set.mem_iUnion.mpr hE)
    · right
      push Not at hE
      have hle : ∑ i : Fin k, (v i).1.toNat ≤ ∑ i : Fin k, (v i).2.toNat := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hE i
        rcases hvi : v i with ⟨a, b⟩
        cases a <;> cases b <;> simp_all
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (2 * d') hle) (Set.mem_ofPred_eq.mp hv)
  have hmeas_le : (ProbComp.eval (certifyProg sample trial d' k l f) true).toReal ≤
      ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure B).toReal +
        ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal := by
    rw [hcert_eq]
    have h1 : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure
        {v | (∑ i : Fin k, (v i).2.toNat) * (2 * d') < k}).toReal ≤
        ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure ((⋃ i : Fin k, E i) ∪ B)).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    have h2 : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure ((⋃ i : Fin k, E i) ∪ B)).toReal ≤
        ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (⋃ i : Fin k, E i)).toReal +
          ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure B).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
    have h3 : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (⋃ i : Fin k, E i)).toReal ≤
        ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal := by
      have heq_u : (⋃ i ∈ (Finset.univ : Finset (Fin k)), E i) = ⋃ i : Fin k, E i := by simp
      rw [← heq_u]
      exact PMF.toOuterMeasure_toReal_biUnion_finset_le _ Finset.univ E
    linarith
  have hB_lt : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure B).toReal <
      Real.exp (-(k : ℝ) / (8 * (d' : ℝ))) := by
    have hmap : (PMF.pi fun _ : Fin k => q₂).toOuterMeasure B =
        (PMF.pi fun _ : Fin k => q₂.map Prod.fst).toOuterMeasure
          {w | ∑ i : Fin k, (if w i then (1 : ℝ) else 0) < (k : ℝ) / (2 * (d' : ℝ))} := by
      rw [← pi_map_fst_eq, PMF.toOuterMeasure_map_apply]
      congr 1
      ext v
      have hd'_pos : (0 : ℝ) < 2 * (d' : ℝ) := by positivity
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, ← nat_sum_toNat_eq_real_sum,
        lt_div_iff₀ hd'_pos]
      exact_mod_cast Iff.rfl
    rw [hmap]
    refine certify_lower_lt hk hd' (q₂.map Prod.fst) ?_
    rw [hfst_true]
    exact hbad
  have hE_lt (i : Fin k) : ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal <
      Real.exp (-(l : ℝ) / (20000 * (f : ℝ))) := by
    have hcoord : (PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i) = q₂ (true, false) := by
      simpa [E, PMF.toOuterMeasure_apply_singleton] using
        pi_coord_toOuterMeasure q₂ {(true, false)} i
    rw [hcoord, htrue_false]
    refine tsum_mul_lt_of_forall_lt (ProbComp.eval sample) Δ
      (fun x => ProbComp.eval (testProg l f (trial x)) true) (Real.exp_pos _) (fun x hx _ => ?_)
      (fun x => PMF.coe_le_one _ _)
    exact testProg_accept_lt hl hf (trial x) hx
  have hsum_E : ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal <
      (k : ℝ) * Real.exp (-(l : ℝ) / (20000 * (f : ℝ))) := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin k, ((PMF.pi fun _ : Fin k => q₂).toOuterMeasure (E i)).toReal
        < ∑ _i : Fin k, Real.exp (-(l : ℝ) / (20000 * (f : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ => hE_lt i
      _ = (k : ℝ) * Real.exp (-(l : ℝ) / (20000 * (f : ℝ))) := by simp
  linarith

/-- `certifyProg` acceptance probability is antitone in the per-input trial acceptance
probability. -/
theorem certifyProg_accept_antitone (sample : ProbComp (List Bool))
    {trial₁ trial₂ : List Bool → ProbComp Bool}
    (hle : ∀ x, ProbComp.eval (trial₁ x) true ≤ ProbComp.eval (trial₂ x) true)
    (d' k l f : ℕ) :
    ProbComp.eval (certifyProg sample trial₂ d' k l f) true ≤
      ProbComp.eval (certifyProg sample trial₁ d' k l f) true := by
  have hstep :
      ProbComp.eval (do let x ← sample; let acc ← testProg l f (trial₁ x); return !acc) true ≤
      ProbComp.eval (do let x ← sample; let acc ← testProg l f (trial₂ x); return !acc) true := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [tsum_fintype, Fintype.sum_bool, Bool.not_true, Bool.not_false, PMF.pure_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add, mul_one]
    have hacc := testProg_accept_antitone l f (hle x)
    have hsum1 := bool_pmf_sum_eq_one (ProbComp.eval (testProg l f (trial₁ x)))
    have hsum2 := bool_pmf_sum_eq_one (ProbComp.eval (testProg l f (trial₂ x)))
    have hne : ProbComp.eval (testProg l f (trial₂ x)) true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have hadd : ProbComp.eval (testProg l f (trial₂ x)) true +
        ProbComp.eval (testProg l f (trial₁ x)) false ≤
        ProbComp.eval (testProg l f (trial₂ x)) true +
        ProbComp.eval (testProg l f (trial₂ x)) false := by
      rw [hsum2]
      calc ProbComp.eval (testProg l f (trial₂ x)) true +
            ProbComp.eval (testProg l f (trial₁ x)) false
          ≤ ProbComp.eval (testProg l f (trial₁ x)) true +
            ProbComp.eval (testProg l f (trial₁ x)) false := add_le_add hacc le_rfl
        _ = 1 := hsum1
    exact ENNReal.le_of_add_le_add_left hne hadd
  exact testProg_accept_antitone k (2 * d') hstep

/-! ### Instantiations for `RandTM` (`lem:test` and `lem:certify`) -/

/-- One `T`-step simulated run of a `RandTM` `A` on input `(x, d')`. -/
noncomputable def runRandTMTrial (A : RandTM) (d' T : ℕ) (x : List Bool) : ProbComp Bool :=
  (fun coins => replayHaltedAccept A.machine coins (autInput (x, d'))) <$> BitString.sampleList T

/-- `runRandTMTrial` accepts with probability exactly `acceptProbLe A x d' T`. -/
theorem eval_runRandTMTrial_true (A : RandTM) (d' T : ℕ) (x : List Bool) :
    ProbComp.eval (runRandTMTrial A d' T x) true = acceptProbLe A x d' T := by
  unfold runRandTMTrial
  rw [ProbComp.eval_map, BitString.eval_sampleList, acceptProbLe_eq_uniform_replayHaltedAccept]
  have hsing : ((BitString.uniformList T).map
      (fun coins => replayHaltedAccept A.machine coins (autInput (x, d')))) true =
      ((BitString.uniformList T).map
        (fun coins => replayHaltedAccept A.machine coins (autInput (x, d')))).toOuterMeasure
          {true} := by
    simp
  rw [hsing, PMF.toOuterMeasure_map_apply]
  congr 1

/-- `Test(A, x, d', T, l, f)` (`hirsch.tex:592-599`) for a `RandTM` `A`. -/
noncomputable def testRandTM (A : RandTM) (x : List Bool) (d' T l f : ℕ) : ProbComp Bool :=
  testProg l f (runRandTMTrial A d' T x)

/-- **Lemma 3.5** (`hirsch.tex:601-613`, `lem:test`) for a `RandTM` `A`. -/
theorem lem_test (A : RandTM) (x : List Bool) {d' T l f : ℕ} (hl : 0 < l) (hf : 0 < f) :
    ((acceptProb A x d').toReal < 1 / ((101 / 100 : ℝ) * (f : ℝ)) →
      (ProbComp.eval (testRandTM A x d' T l f) false).toReal <
        Real.exp (-(l : ℝ) / (30300 * (f : ℝ)))) ∧
    (1 / ((99 / 100 : ℝ) * (f : ℝ)) < (acceptProbLe A x d' T).toReal →
      (ProbComp.eval (testRandTM A x d' T l f) true).toReal <
        Real.exp (-(l : ℝ) / (20000 * (f : ℝ)))) := by
  constructor
  · intro h
    refine testProg_reject_lt hl hf (runRandTMTrial A d' T x) ?_
    rw [eval_runRandTMTrial_true]
    have hle : (acceptProbLe A x d' T).toReal ≤ (acceptProb A x d').toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (acceptProb_le_one A x d'))
        (acceptProbLe_le_acceptProb A x d' T)
    exact hle.trans_lt h
  · intro h
    refine testProg_accept_lt hl hf (runRandTMTrial A d' T x) ?_
    rwa [eval_runRandTMTrial_true]

/-- `Certify(A, n, d', T, k, l, f)` (`hirsch.tex:626-634`) for a `RandTM` `A` using a sampler
`sampleN` for `D_n`. -/
noncomputable def certifyRandTM (sampleN : ProbComp (List Bool)) (A : RandTM) (d' T k l f : ℕ) :
    ProbComp Bool :=
  certifyProg sampleN (runRandTMTrial A d' T) d' k l f

/-- **Lemma 3.6** (`hirsch.tex:637-663`, `lem:certify`) for a `RandTM` `A` and distributional
proving problem `P`. -/
theorem lem_certify (P : DistProvingProblem) (n : ℕ) (sampleN : ProbComp (List Bool))
    (hsample : ProbComp.eval sampleN = P.ens.dist n) (A : RandTM)
    {d' T k l f : ℕ} (hd' : 0 < d') (hk : 0 < k) (hl : 0 < l) (hf : 0 < f) :
    (((P.ens.dist n).toOuterMeasure
        {r | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) < (acceptProb A r d').toReal}).toReal <
        1 / (4 * (d' : ℝ)) →
      (ProbComp.eval (certifyRandTM sampleN A d' T k l f) false).toReal <
        Real.exp (-(k : ℝ) / (12 * (d' : ℝ))) +
          (k : ℝ) * Real.exp (-(l : ℝ) / (30300 * (f : ℝ)))) ∧
    (1 / (d' : ℝ) ≤ ((P.ens.dist n).toOuterMeasure
        {r | 1 / ((99 / 100 : ℝ) * (f : ℝ)) < (acceptProbLe A r d' T).toReal}).toReal →
      (ProbComp.eval (certifyRandTM sampleN A d' T k l f) true).toReal <
        Real.exp (-(k : ℝ) / (8 * (d' : ℝ))) +
          (k : ℝ) * Real.exp (-(l : ℝ) / (20000 * (f : ℝ)))) := by
  constructor
  · intro hcorr
    refine certifyProg_reject_lt sampleN (runRandTMTrial A d' T) hd' hk hl hf ?_
    rw [hsample]
    have hsub : {x | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) <
          (ProbComp.eval (runRandTMTrial A d' T x) true).toReal} ⊆
        {r | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) < (acceptProb A r d').toReal} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, eval_runRandTMTrial_true] at hr ⊢
      have hle : (acceptProbLe A r d' T).toReal ≤ (acceptProb A r d').toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (acceptProb_le_one A r d'))
          (acceptProbLe_le_acceptProb A r d' T)
      exact hr.trans_le hle
    exact (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.toOuterMeasure_le_one _ _)) ((P.ens.dist n).toOuterMeasure.mono hsub)).trans_lt hcorr
  · intro hbad
    refine certifyProg_accept_lt sampleN (runRandTMTrial A d' T) hd' hk hl hf ?_
    simpa only [hsample, eval_runRandTMTrial_true] using hbad

/-- Polynomial-time certification compiler: if `sample`, `trial`, and the unary parameters
`(d', k, l, f)` are PPT/polytime on `α`, then `certifyProg` is `IsPPTOn`. -/
theorem isPPTOn_certifyProg {α : Type} {encIn : α ↪ List Bool}
    {sample : α → ProbComp (List Bool)} {trial : α → List Bool → ProbComp Bool}
    {d' k l f : α → ℕ}
    (hsample : IsPPTOn encIn encBits sample)
    (htrial : IsPPTOn (encPair encIn encBits) encBool (fun p => trial p.1 p.2))
    (hd' : ComputableInPolyTime d' encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hf : ComputableInPolyTime f encIn encUnary) :
    IsPPTOn encIn encBool
      (fun a => certifyProg (sample a) (trial a) (d' a) (k a) (l a) (f a)) := by
  have htest : IsPPTOn (encPair encIn encBits) encBool
      (fun p : α × List Bool => testProg (l p.1) (f p.1) (trial p.1 p.2)) :=
    IsPPTOn.testProbabilityLT htrial (hl.comp (ComputableInPolyTime.fst encIn encBits))
      (ComputableInPolyTime.const 1) (hf.comp (ComputableInPolyTime.fst encIn encBits))
  have hnotTest : IsPPTOn (encPair encIn encBits) encBool
      (fun p : α × List Bool => do
        let acc ← testProg (l p.1) (f p.1) (trial p.1 p.2)
        return !acc) := by
    have hmap := htest.map ComputableInPolyTime.bool_not
    refine hmap.congr fun p => ?_
    simp [ProbComp.eval_map, PMF.map]
  have hinner : IsPPTOn encIn encBool
      (fun a => do
        let x ← sample a
        let acc ← testProg (l a) (f a) (trial a x)
        return !acc) :=
    hsample.bind_with hnotTest
  have h2d' : ComputableInPolyTime (fun a => 2 * d' a) encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd'
  exact IsPPTOn.testProbabilityLT hinner hk (ComputableInPolyTime.const 1) h2d'

end Papers.arxiv_0908_2707
