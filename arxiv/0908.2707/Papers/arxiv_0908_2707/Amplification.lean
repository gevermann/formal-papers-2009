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

public import CslibFrontier.Probability.Product
public import Papers.arxiv_0908_2707.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_0908_2707.Certification
import Papers.arxiv_0908_2707.Chernoff

/-!
# Error Amplification for Heuristic Automatizers (Lemma 3.3)

This module formalizes Lemma 3.3 (`hirsch.tex:506-536`, `lem:amp`) of `arXiv:0908.2707`:

* `half_le_pi_bernoulli_ge_three_eighths`: for every `k ≥ 1` and Bernoulli parameter `≥ 1/2`, the
  probability that at least `3k/8` of `k` i.i.d. draws equal `true` is at least `1/2`.
* `one_le_medianTime`: every automatizer accepting `(x, d)` with probability `1` has
  `1 ≤ medianTime W x d`.
* `lem_amplification`: **Lemma 3.3** (`hirsch.tex:506-536`), constructing a
  `(4, exp (-m(|x|, d) / 48))`-correct automatizer `S` simulating `W` with strong simulation bound
  `probTime S (1 - exp (-m(|x|, d) / 64)) x d ≤ max_{d' ≤ q(d*|x|)} p(medianTime W x d' * |x| * d)`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped BigOperators ENNReal

/-! ### Elementary Bernoulli and median-time helpers -/

/-- For any `k > 0` and any Bernoulli distribution `q` with `(q true).toReal ≥ 1/2`, at least
`3k/8` of `k` independent draws equal `true` with probability at least `1/2`. -/
theorem half_le_pi_bernoulli_ge_three_eighths {k : ℕ} (_hk : 0 < k) (q : PMF Bool)
    (hq : (1 / 2 : ℝ) ≤ (q true).toReal) :
    (1 / 2 : ℝ) ≤ ((PMF.pi fun _ : Fin k => q).toOuterMeasure
      {v | 3 * k ≤ 8 * ∑ i : Fin k, (v i).toNat}).toReal := by
  classical
  let u : PMF Bool := PMF.uniformOfFintype Bool
  let S : Set (Fin k → Bool) := {v | 3 * k ≤ 8 * ∑ i : Fin k, (v i).toNat}
  have hu_le : u true ≤ q true := by
    have hu_val : u true = ENNReal.ofReal (1 / 2 : ℝ) := by
      simp [u, PMF.uniformOfFintype_apply]
    have hq_ne : q true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one q true)
    rw [hu_val, ← ENNReal.ofReal_toReal hq_ne]
    exact ENNReal.ofReal_le_ofReal hq
  have hup : ∀ a b : Fin k → Bool, a ≤ b → a ∈ S → b ∈ S := by
    intro a b hab ha
    have hsum : ∑ i : Fin k, (a i).toNat ≤ ∑ i : Fin k, (b i).toNat := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hab i
      cases ha' : a i <;> cases hb' : b i
      · simp
      · simp
      · rw [ha', hb'] at hi; exact Bool.noConfusion (hi rfl)
      · simp
    exact (Set.mem_ofPred_eq.mp ha).trans (Nat.mul_le_mul_left 8 hsum)
  have hmono : (PMF.pi fun _ : Fin k => u).toOuterMeasure S ≤
      (PMF.pi fun _ : Fin k => q).toOuterMeasure S :=
    pi_bool_toOuterMeasure_mono (fun _ => hu_le) hup
  -- Under uniform fair coins, complementing `v ↦ !v` injects `Sᶜ` into `S`, so `|S| ≥ 2^k / 2`.
  have hcard_le : (Finset.univ.filter fun v : Fin k → Bool => v ∉ S).card ≤
      (Finset.univ.filter fun v : Fin k → Bool => v ∈ S).card := by
    refine Finset.card_le_card_of_injOn (fun v i => !v i) (fun v hv => ?_) (fun a _ b _ h => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S,
        Set.mem_ofPred_eq, not_le] at hv ⊢
      have hcomp : (∑ i : Fin k, (v i).toNat) + (∑ i : Fin k, (!v i).toNat) = k := by
        rw [← Finset.sum_add_distrib]
        have hpt (i : Fin k) : (v i).toNat + (!v i).toNat = 1 := by cases v i <;> rfl
        simp [hpt]
      omega
    · ext i
      have hi := congrFun h i
      cases ha' : a i <;> cases hb' : b i <;> simp_all
  have hsum_card : (Finset.univ.filter fun v : Fin k → Bool => v ∈ S).card +
      (Finset.univ.filter fun v : Fin k → Bool => v ∉ S).card = 2 ^ k := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hpt (v : Fin k → Bool) : (if v ∈ S then 1 else 0) + (if v ∉ S then 1 else 0) = 1 := by
      by_cases h : v ∈ S <;> simp [h]
    simp_rw [hpt]
    simp
  have htwo_mul : 2 ^ k ≤ 2 * (Finset.univ.filter fun v : Fin k → Bool => v ∈ S).card := by omega
  have hu_pi_eq (v : Fin k → Bool) : (PMF.pi fun _ : Fin k => u) v = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [PMF.pi_apply, u, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hu_meas : ((PMF.pi fun _ : Fin k => u).toOuterMeasure S).toReal =
      ((Finset.univ.filter fun v : Fin k → Bool => v ∈ S).card : ℝ) / (2 ^ k : ℝ) := by
    rw [PMF.toOuterMeasure_apply_fintype]
    have hsum : (∑ v : Fin k → Bool, S.indicator (⇑(PMF.pi fun _ : Fin k => u)) v) =
        ((Finset.univ.filter fun v : Fin k → Bool => v ∈ S).card : ℝ≥0∞) *
          ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
      simp_rw [Set.indicator_apply, hu_pi_eq]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  have hhalf_u : (1 / 2 : ℝ) ≤ ((PMF.pi fun _ : Fin k => u).toOuterMeasure S).toReal := by
    rw [hu_meas, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hreal :
        (2 : ℝ) ^ k ≤ 2 * ((Finset.univ.filter fun v : Fin k → Bool => v ∈ S).card : ℝ) := by
      exact_mod_cast htwo_mul
    linarith
  exact hhalf_u.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmono)

/-- Every machine accepting `(x, d)` with probability `1` has median time at least `1`. -/
theorem one_le_medianTime {W : RandTM} {x : List Bool} {d : ℕ} (hacc : acceptProb W x d = 1) :
    1 ≤ medianTime W x d := by
  by_contra h
  have h0 : medianTime W x d = 0 := by omega
  have hspec := medianTime_spec hacc
  rw [h0, stopProbLe_zero, ENNReal.toReal_zero] at hspec
  norm_num at hspec

/-! ### Helper lemmas for amplification -/

private theorem one_sub_mul_le_pow_real {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow_real h0 h1 k
    have hnonneg : 0 ≤ 1 - δ := by linarith
    have hmul : (1 - (k : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ k * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih hnonneg
    have hsq : 0 ≤ (k : ℝ) * δ * δ := by positivity
    push_cast
    rw [pow_succ]
    linarith

private theorem pi_uniform_fin_succ (k r : ℕ) :
    (PMF.pi fun _ : Fin k => PMF.uniformOfFintype (Fin (r + 1) → Bool)) =
      (PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.pi fun _ : Fin k => PMF.uniformOfFintype (Fin r → Bool)).map
          fun exts i => Fin.cons (α := fun _ => Bool) (b i) (exts i) := by
  ext w
  rw [PMF.bind_apply, PMF.pi_apply]
  have hinner (b : Fin k → Bool) :
      ((PMF.pi fun _ : Fin k => PMF.uniformOfFintype (Fin r → Bool)).map
        (fun exts i => Fin.cons (α := fun _ => Bool) (b i) (exts i))) w =
      if b = (fun i => w i 0) then ((2 ^ (k * r) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.map_apply]
    by_cases hb : b = fun i => w i 0
    · rw [ite_eq_left hb]
      have heq (exts : Fin k → Fin r → Bool) :
          (w = fun i => Fin.cons (α := fun _ => Bool) (b i) (exts i)) ↔
            exts = fun i => Fin.tail (w i) := by
        constructor
        · intro hw
          ext i j
          simpa [Fin.tail] using congrFun (congrFun hw.symm i) j.succ
        · intro he
          subst he
          ext i j
          have hbi : b i = w i 0 := congrFun hb i
          rw [hbi]
          exact (congrFun (Fin.cons_self_tail (w i)) j).symm
      simp_rw [heq]
      rw [tsum_ite_eq, PMF.pi_apply]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ]
      rw [← ENNReal.inv_pow, ← Nat.cast_pow, ← pow_mul, mul_comm r k]
    · rw [ite_eq_right hb]
      refine tsum_eq_zero_iff.mpr fun exts => ?_
      have hne : w ≠ fun i => Fin.cons (α := fun _ => Bool) (b i) (exts i) := by
        intro hw
        apply hb
        ext i
        simpa using (congrFun (congrFun hw i) 0).symm
      rw [ite_eq_right hne]
  simp_rw [hinner]
  have hterm (b : Fin k → Bool) :
      (PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool) b *
        (if b = fun i => w i 0 then ((2 ^ (k * r) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      if b = fun i => w i 0 then ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ (k * r) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
    by_cases hb : b = fun i => w i 0
    · rw [ite_eq_left hb, ite_eq_left hb, PMF.pi_apply]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.inv_pow]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.inv_pow, ← Nat.cast_pow, ← pow_mul,
    ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul, ← pow_add, show k + k * r = (r + 1) * k by ring]

/-! ### Lemma 3.3 (`hirsch.tex:506-536`, `lem:amp`) -/

/-- **Lemma 3.3** (`hirsch.tex:506-536`, `lem:amp`): every automatizer `W` for `P` is simulated
by a `(4, exp (-m(|x|, d) / 48))`-correct automatizer `S`, where `m(|x|, d) > 0` is computable in
polynomial time in unary from `(|x|, d)`. Moreover, `S` satisfies the strong simulation bound
`probTime S (1 - exp (-m(|x|, d) / 64)) x d ≤
  max_{d' ≤ q(d*|x|)} p(medianTime W x d' * |x| * d)`. -/
theorem lem_amplification (P : DistProvingProblem) (W : RandTM) (hW : IsAutomatizer P W)
    (m : ℕ → ℕ → ℕ) (hm_pos : ∀ n d, 0 < d → 0 < m n d)
    (hm_pt : ComputableInPolyTime (fun p : ℕ × ℕ => m p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    ∃ (S : RandTM) (p q : Polynomial ℕ),
      IsCorrectAutomatizer P 4 (fun n d => Real.exp (-(m n d : ℝ) / 48)) S ∧
      Simulates P S W ∧
      ∀ x ∈ P.lang, ∀ d, 0 < d →
        probTime S (1 - Real.exp (-(m x.length d : ℝ) / 64)) x d ≤
          (Finset.Icc 1 (q.eval (d * x.length))).sup fun d' =>
            p.eval (medianTime W x d' * x.length * d) := by
  classical
  rw [isAutomatizer_iff, isCorrectAutomatizer_iff] at hW
  -- Extract a polynomial bound on `m n d` from `hm_pt`.
  obtain ⟨cm, dm, hcm⟩ := hm_pt.polyBounded_length.exists_le
  have hm_le (n d : ℕ) : m n d ≤ cm * (2 * n + 1 + d + 1) ^ dm := by
    have h := hcm (n, d)
    simpa only [length_encPair, encUnary_apply, List.length_replicate] using h
  -- State space: `((x, d), copies)` where `copies` holds `m |x| d` parallel coin histories.
  let σ := (List Bool × ℕ) × List (List Bool)
  let encσ : σ ↪ List Bool := encPair autInput (encList encBits)
  let init : List Bool × ℕ → σ := fun a => (a, List.replicate (m a.1.length a.2) [])
  let round (s : σ) : ProbComp (Option σ) := do
    let bits ← OracleComp.replicate s.2.length (ProbComp.uniform Bool)
    let copies' := (s.2.zip bits).map fun p => p.1 ++ [p.2]
    let halted := copies'.countP fun cs =>
      replayHaltedAccept W.machine cs (autInput (s.1.1, 4 * s.1.2))
    pure (if 3 * copies'.length ≤ 8 * halted then none else some (s.1, copies'))
  have hm_aut : ComputableInPolyTime (fun a : List Bool × ℕ => m a.1.length a.2)
      autInput encUnary := by
    have hlen : ComputableInPolyTime (fun a : List Bool × ℕ => a.1.length) autInput encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)
    exact hm_pt.comp (hlen.prod (ComputableInPolyTime.snd encBits encUnary))
  have hinit : ComputableInPolyTime init autInput encσ :=
    ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.replicate hm_aut (ComputableInPolyTime.const ([] : List Bool)))
  have hround : IsPPTOn encσ (encOption encσ) round := by
    have hlen : ComputableInPolyTime (fun s : σ => s.2.length) encσ encUnary :=
      (ComputableInPolyTime.length_list encBits).comp
        (ComputableInPolyTime.snd autInput (encList encBits))
    have hbits : IsPPTOn encσ (encList encBool)
        (fun s : σ => OracleComp.replicate s.2.length (ProbComp.uniform Bool)) :=
      IsPPTOn.replicate (isPPTOn_uniform_bool encσ) hlen
    refine IsPPTOn.bind_with hbits ?_
    let encP := encPair encσ (encList encBool)
    have hcopies : ComputableInPolyTime (fun p : σ × List Bool => p.1.2) encP (encList encBits) :=
      (ComputableInPolyTime.snd autInput (encList encBits)).comp
        (ComputableInPolyTime.fst encσ (encList encBool))
    have hzip : ComputableInPolyTime (fun p : σ × List Bool => p.1.2.zip p.2) encP
        (encList (encPair encBits encBool)) :=
      (ComputableInPolyTime.zip encBits encBool).comp
        (hcopies.prod (ComputableInPolyTime.snd encσ (encList encBool)))
    have happ_item : ComputableInPolyTime
        (fun q : (σ × List Bool) × (List Bool × Bool) => q.2.1 ++ [q.2.2])
        (encPair encP (encPair encBits encBool)) encBits := by
      have h1 : ComputableInPolyTime
          (fun q : (σ × List Bool) × (List Bool × Bool) => q.2.1)
          (encPair encP (encPair encBits encBool)) encBits :=
        (ComputableInPolyTime.fst encBits encBool).comp
          (ComputableInPolyTime.snd encP (encPair encBits encBool))
      have h2 : ComputableInPolyTime
          (fun q : (σ × List Bool) × (List Bool × Bool) => [q.2.2])
          (encPair encP (encPair encBits encBool)) encBits :=
        (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
          (f := fun b => [b]) (fun _ => rfl)).comp
          ((ComputableInPolyTime.snd encBits encBool).comp
            (ComputableInPolyTime.snd encP (encPair encBits encBool)))
      exact ComputableInPolyTime.bitsAppend h1 h2
    have hcopies' : ComputableInPolyTime
        (fun p : σ × List Bool => (p.1.2.zip p.2).map fun q => q.1 ++ [q.2])
        encP (encList encBits) :=
      ComputableInPolyTime.mapWithInput hzip happ_item
    have htest : ComputableInPolyTime
        (fun q : (σ × List Bool) × List Bool =>
          replayHaltedAccept W.machine q.2 (autInput (q.1.1.1.1, 4 * q.1.1.1.2)))
        (encPair encP encBits) encBool := by
      have hx : ComputableInPolyTime
          (fun q : (σ × List Bool) × List Bool => q.1.1.1.1)
          (encPair encP encBits) encBits :=
        (ComputableInPolyTime.fst encBits encUnary).comp
          ((ComputableInPolyTime.fst autInput (encList encBits)).comp
            ((ComputableInPolyTime.fst encσ (encList encBool)).comp
              (ComputableInPolyTime.fst encP encBits)))
      have hd : ComputableInPolyTime
          (fun q : (σ × List Bool) × List Bool => q.1.1.1.2)
          (encPair encP encBits) encUnary :=
        (ComputableInPolyTime.snd encBits encUnary).comp
          ((ComputableInPolyTime.fst autInput (encList encBits)).comp
            ((ComputableInPolyTime.fst encσ (encList encBool)).comp
              (ComputableInPolyTime.fst encP encBits)))
      have h4d : ComputableInPolyTime
          (fun q : (σ × List Bool) × List Bool => 4 * q.1.1.1.2)
          (encPair encP encBits) encUnary :=
        ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hd
      have harg_w : ComputableInPolyTime
          (fun q : (σ × List Bool) × List Bool => autInput (q.1.1.1.1, 4 * q.1.1.1.2))
          (encPair encP encBits) encBits :=
        (ComputableInPolyTime.of_eq (encIn := autInput) (encOut := encBits)
          (f := autInput) (fun _ => rfl)).comp (hx.prod h4d)
      exact (computableInPolyTime_replayHaltedAccept W.machine).comp
        ((ComputableInPolyTime.snd encP encBits).prod harg_w)
    have hhalted : ComputableInPolyTime
        (fun p : σ × List Bool =>
          ((p.1.2.zip p.2).map fun q => q.1 ++ [q.2]).countP fun cs =>
            replayHaltedAccept W.machine cs (autInput (p.1.1.1, 4 * p.1.1.2)))
        encP encUnary :=
      ComputableInPolyTime.countPWithInput hcopies' htest
    have hlen' : ComputableInPolyTime
        (fun p : σ × List Bool => ((p.1.2.zip p.2).map fun q => q.1 ++ [q.2]).length)
        encP encUnary :=
      (ComputableInPolyTime.length_list encBits).comp hcopies'
    have hcond : ComputableInPolyTime
        (fun p : σ × List Bool =>
          decide (3 * ((p.1.2.zip p.2).map fun q => q.1 ++ [q.2]).length ≤
            8 * ((p.1.2.zip p.2).map fun q => q.1 ++ [q.2]).countP fun cs =>
              replayHaltedAccept W.machine cs (autInput (p.1.1.1, 4 * p.1.1.2))))
        encP encBool :=
      ComputableInPolyTime.unary_le'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen')
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hhalted)
    have hsome : ComputableInPolyTime
        (fun p : σ × List Bool =>
          some (p.1.1, (p.1.2.zip p.2).map fun q => q.1 ++ [q.2]))
        encP (encOption encσ) := by
      have hp1 : ComputableInPolyTime (fun p : σ × List Bool => p.1.1) encP autInput :=
        (ComputableInPolyTime.fst autInput (encList encBits)).comp
          (ComputableInPolyTime.fst encσ (encList encBool))
      exact (ComputableInPolyTime.optionSome encσ).comp (hp1.prod hcopies')
    convert (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const none) hsome).isPPTOn
      using 1
    funext pair
    simp
  -- Invariant and polynomial state-length bound.
  let inv (a : List Bool × ℕ) (r : ℕ) (s : σ) : Prop :=
    s.1 = a ∧ s.2.length = m a.1.length a.2 ∧ ∀ cs ∈ s.2, cs.length = r
  have hinv0 (a : List Bool × ℕ) : inv a 0 (init a) := by
    refine ⟨rfl, by simp [init], fun cs hcs => ?_⟩
    simp only [init, List.mem_replicate] at hcs
    simp [hcs.2]
  have hinv_step (a : List Bool × ℕ) (r : ℕ) (s : σ) (hs : inv a r s) (s' : σ)
      (hs' : some s' ∈ (ProbComp.eval (round s)).support) : inv a (r + 1) s' := by
    dsimp only [round] at hs'
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs'
    obtain ⟨bits, hbits, hret⟩ := hs'
    rw [ProbComp.eval_replicate, PMF.mem_support_map_iff] at hbits
    obtain ⟨bv, _, rfl⟩ := hbits
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hret
    by_cases hacc : 3 * ((s.2.zip (List.ofFn bv)).map fun p => p.1 ++ [p.2]).length ≤
        8 * ((s.2.zip (List.ofFn bv)).map fun p => p.1 ++ [p.2]).countP
          (fun cs => replayHaltedAccept W.machine cs (autInput (s.1.1, 4 * s.1.2)))
    · rw [ite_eq_left hacc] at hret; simp at hret
    · rw [ite_eq_right hacc, Option.some.injEq] at hret
      subst hret
      refine ⟨hs.1, ?_, ?_⟩
      · simp [hs.2.1]
      · intro cs hcs
        rw [List.mem_map] at hcs
        obtain ⟨⟨cs₀, b⟩, hmem, rfl⟩ := hcs
        have hcs₀ : cs₀ ∈ s.2 := (List.of_mem_zip hmem).1
        simp [hs.2.2 cs₀ hcs₀]
  let Lbound (a : List Bool × ℕ) (r : ℕ) : ℕ :=
    2 * (autInput a).length + 1 + m a.1.length a.2 * (2 * r + 1)
  have hL_mono (a : List Bool × ℕ) : Monotone (Lbound a) := fun r₁ r₂ h => by
    dsimp only [Lbound]
    have hmul : m a.1.length a.2 * (2 * r₁ + 1) ≤ m a.1.length a.2 * (2 * r₂ + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hL_poly : ∃ P : Polynomial ℕ, ∀ a r, Lbound a r ≤ P.eval ((autInput a).length + r) := by
    let P : Polynomial ℕ :=
      Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
        Polynomial.C cm * (Polynomial.X + Polynomial.C 1) ^ dm *
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
    refine ⟨P, fun a r => ?_⟩
    have hm1 : m a.1.length a.2 ≤ cm * ((autInput a).length + r + 1) ^ dm := by
      have hlen_aut : (autInput a).length = 2 * a.1.length + 1 + a.2 := autInput_length a.1 a.2
      exact (hm_le a.1.length a.2).trans
        (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left (by omega) dm))
    have hmul : m a.1.length a.2 * (2 * r + 1) ≤
        cm * ((autInput a).length + r + 1) ^ dm * (2 * ((autInput a).length + r) + 1) :=
      Nat.mul_le_mul hm1 (by omega)
    dsimp only [Lbound, P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hL_bound (a : List Bool × ℕ) (r : ℕ) (s : σ) (hs : inv a r s) :
      (encσ s).length ≤ Lbound a r := by
    dsimp only [encσ, Lbound]
    rw [length_encPair, hs.1]
    have hlist : (encList encBits s.2).length ≤ s.2.length * (2 * r + 1) :=
      length_encList_le encBits s.2 fun cs hcs => by simpa [encBits_apply] using (hs.2.2 cs hcs).le
    rw [hs.2.1] at hlist
    omega
  obtain ⟨kM, StateM, hfinM, M, Tpoly, hdiv, hlow, hup⟩ :=
    exists_semidecision_machine init round hinit hround inv hinv0 hinv_step Lbound hL_mono
      hL_poly hL_bound
  let S : RandTM := ⟨kM, StateM, M⟩
  -- Exact characterization of `hitProb` for `round`.
  have hhit_eq : ∀ (x : List Bool) (d k r : ℕ) (f : Fin k → List Bool),
      ¬ (3 * k ≤ 8 * ∑ i : Fin k,
          (replayHaltedAccept W.machine (f i) (autInput (x, 4 * d))).toNat) →
      hitProb round r ((x, d), List.ofFn f) =
        (PMF.pi fun _ : Fin k => PMF.uniformOfFintype (Fin r → Bool)).toOuterMeasure
          {exts | 3 * k ≤ 8 * ∑ i : Fin k,
            (replayHaltedAccept W.machine (f i ++ List.ofFn (exts i))
              (autInput (x, 4 * d))).toNat} := by
    intro x d k r
    induction r with
    | zero =>
      intro f hf
      rw [hitProb_zero]
      symm
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun exts => ?_
      rw [Set.indicator_of_notMem]
      simp [hf]
    | succ r ih =>
      intro f _
      rw [hitProb_succ]
      let pred : List Bool → Bool := fun cs =>
        replayHaltedAccept W.machine cs (autInput (x, 4 * d))
      let step (b : Fin k → Bool) : Option σ :=
        let g : Fin k → List Bool := fun i => f i ++ [b i]
        if 3 * k ≤ 8 * ∑ i : Fin k, (pred (g i)).toNat then none
        else some ((x, d), List.ofFn g)
      have hround_eq : ProbComp.eval (round ((x, d), List.ofFn f)) =
          (PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).map step := by
        dsimp only [round]
        rw [List.length_ofFn, ProbComp.eval_bind, ProbComp.eval_replicate, PMF.bind_map]
        have hfun : (fun b : Fin k → Bool =>
            ProbComp.eval (pure (if 3 * ((List.ofFn f).zip (List.ofFn b) |>.map
                fun p => p.1 ++ [p.2]).length ≤
              8 * ((List.ofFn f).zip (List.ofFn b) |>.map fun p => p.1 ++ [p.2]).countP pred
              then none else some ((x, d), (List.ofFn f).zip (List.ofFn b) |>.map
                fun p => p.1 ++ [p.2])))) =
            fun b => PMF.pure (step b) := by
          funext b
          have hzip_map : ((List.ofFn f).zip (List.ofFn b)).map (fun p => p.1 ++ [p.2]) =
              List.ofFn fun i : Fin k => f i ++ [b i] := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            simp
          have hcount_gen : ∀ l : List (List Bool),
              l.countP pred = (l.map fun cs => (pred cs).toNat).sum := by
            intro l
            induction l with
            | nil => rfl
            | cons a l ih => cases h : pred a <;> simp [h, ih, Nat.add_comm]
          have hcount : (List.ofFn fun i : Fin k => f i ++ [b i]).countP pred =
              ∑ i : Fin k, (pred (f i ++ [b i])).toNat := by
            rw [hcount_gen, List.map_ofFn, List.sum_ofFn]
            rfl
          rw [hzip_map, List.length_ofFn, hcount, ProbComp.eval_pure]
        ext o
        rw [PMF.map, PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun b => ?_
        dsimp only [Function.comp_apply]
        rw [congrFun hfun b, ProbComp.eval_uniform]
      rw [hround_eq]
      let hfn (o : Option σ) : ℝ≥0∞ := match o with | none => 1 | some s' => hitProb round r s'
      have hlhs : ((PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).map step) none +
            ∑' s' : σ, ((PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).map step) (some s') *
              hitProb round r s' =
          ∑' b : Fin k → Bool, (PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool) b *
            hfn (step b) := by
        have h1 : ((PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).map step) none +
              ∑' s' : σ, ((PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).map step) (some s') *
                hitProb round r s' =
            ∑' o : Option σ, ((PMF.pi fun _ : Fin k => PMF.uniformOfFintype Bool).map step) o *
              hfn o := by
          rw [tsum_option_eq]; simp [hfn]
        rw [h1]
        simp only [PMF.map, PMF.bind_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun b => ?_
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
        congr 1
        simp [PMF.pure_apply]
      rw [hlhs, pi_uniform_fin_succ, PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun b => ?_
      congr 1
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun (exts : Fin k → Fin r → Bool) (i : Fin k) =>
            Fin.cons (α := fun _ => Bool) (b i) (exts i)) ⁻¹'
            {exts : Fin k → Fin (r + 1) → Bool |
              3 * k ≤ 8 * ∑ i : Fin k, (pred (f i ++ List.ofFn (exts i))).toNat} =
          {exts : Fin k → Fin r → Bool | 3 * k ≤ 8 * ∑ i : Fin k,
            (pred ((f i ++ [b i]) ++ List.ofFn (exts i))).toNat} := by
        ext exts
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.ofFn_succ, List.append_assoc,
          List.singleton_append]
        rfl
      rw [hpre]
      dsimp only [step]
      by_cases hcond : 3 * k ≤ 8 * ∑ i : Fin k, (pred (f i ++ [b i])).toNat
      · rw [ite_eq_left hcond]
        dsimp only [hfn]
        have hall : {exts : Fin k → Fin r → Bool | 3 * k ≤ 8 * ∑ i : Fin k,
            (pred ((f i ++ [b i]) ++ List.ofFn (exts i))).toNat} = Set.univ := by
          ext exts
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          have hle : ∑ i : Fin k, (pred (f i ++ [b i])).toNat ≤
              ∑ i : Fin k, (pred ((f i ++ [b i]) ++ List.ofFn (exts i))).toNat := by
            refine Finset.sum_le_sum fun i _ => ?_
            cases h1 : pred (f i ++ [b i])
            · simp
            · have h2 := replayHaltedAccept_append_of_eq_true W.machine (f i ++ [b i])
                (List.ofFn (exts i)) (autInput (x, 4 * d)) h1
              simp only [pred]
              rw [h2]
          exact hcond.trans (Nat.mul_le_mul_left 8 hle)
        rw [hall, PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ, PMF.tsum_coe]
      · rw [ite_eq_right hcond]
        dsimp only [hfn]
        exact ih (fun i => f i ++ [b i]) hcond
  -- Specialize `hhit_eq` to `init (x, d)` as a `PMF.pi` over `q_r : PMF Bool`.
  let qAt (x : List Bool) (d r : ℕ) : PMF Bool :=
    (PMF.uniformOfFintype (Fin r → Bool)).map fun u =>
      replayHaltedAccept W.machine (List.ofFn u) (autInput (x, 4 * d))
  have hqAt_true (x : List Bool) (d r : ℕ) :
      qAt x d r true = acceptProbLe W x (4 * d) r := by
    rw [acceptProbLe_eq_uniform_replayHaltedAccept]
    dsimp only [qAt]
    have hsing : ((PMF.uniformOfFintype (Fin r → Bool)).map fun u =>
        replayHaltedAccept W.machine (List.ofFn u) (autInput (x, 4 * d))) true =
        ((PMF.uniformOfFintype (Fin r → Bool)).map fun u =>
          replayHaltedAccept W.machine (List.ofFn u) (autInput (x, 4 * d))).toOuterMeasure
            {true} := by simp
    rw [hsing, PMF.toOuterMeasure_map_apply]
    unfold BitString.uniformList
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have hhit_init (x : List Bool) {d : ℕ} (hd : 0 < d) (r : ℕ) :
      hitProb round r (init (x, d)) =
        (PMF.pi fun _ : Fin (m x.length d) => qAt x d r).toOuterMeasure
          {v | 3 * m x.length d ≤ 8 * ∑ i : Fin (m x.length d), (v i).toNat} := by
    have hmk : 0 < m x.length d := hm_pos x.length d hd
    have hinit_eq : init (x, d) = ((x, d), List.ofFn fun _ : Fin (m x.length d) => []) := by
      simp [init]
    rw [hinit_eq, hhit_eq x d (m x.length d) r (fun _ => []) (by simp; omega)]
    have hmap := (PMF.pi_map (fun _ : Fin (m x.length d) => PMF.uniformOfFintype (Fin r → Bool))
      (fun _ u => replayHaltedAccept W.machine (List.ofFn u) (autInput (x, 4 * d)))).symm
    have hq_eq : (fun _ : Fin (m x.length d) => qAt x d r) =
        fun _ => (PMF.uniformOfFintype (Fin r → Bool)).map
          (fun u => replayHaltedAccept W.machine (List.ofFn u) (autInput (x, 4 * d))) := rfl
    rw [hq_eq, ← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  -- Build polynomials `p` and `q` for both `Simulates` and strong simulation.
  let pSim : Polynomial ℕ := Tpoly.comp (Polynomial.C 5 * Polynomial.X)
  let qSim : Polynomial ℕ := Polynomial.C 4 * Polynomial.X
  have htime_le (x : List Bool) (hx : x ∈ P.lang) {d : ℕ} (hd : 0 < d) :
      Tpoly.eval ((autInput (x, d)).length + medianTime W x (4 * d)) ≤
        pSim.eval (medianTime W x (4 * d) * x.length * d) := by
    have h1x : 1 ≤ x.length := P.one_le_length_of_mem hx
    have haccW : acceptProb W x (4 * d) = 1 := hW.2.2.2.1 x hx (4 * d) (by omega)
    have h1t : 1 ≤ medianTime W x (4 * d) := one_le_medianTime haccW
    have hlen_aut : (autInput (x, d)).length = 2 * x.length + 1 + d := autInput_length x d
    have hle : (autInput (x, d)).length + medianTime W x (4 * d) ≤
        5 * (medianTime W x (4 * d) * x.length * d) := by
      have h1 : x.length ≤ medianTime W x (4 * d) * x.length * d := by
        have := Nat.mul_le_mul_right x.length h1t
        have := Nat.mul_le_mul_left (medianTime W x (4 * d) * x.length) hd
        nlinarith
      have h2 : d ≤ medianTime W x (4 * d) * x.length * d := by
        have := Nat.mul_le_mul h1t h1x
        nlinarith
      have h3 : medianTime W x (4 * d) ≤ medianTime W x (4 * d) * x.length * d := by
        have := Nat.mul_le_mul h1x hd
        nlinarith
      omega
    have hev := polynomial_nat_eval_mono Tpoly hle
    simpa [pSim, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hev
  have h4d_mem (x : List Bool) (hx : x ∈ P.lang) {d : ℕ} (hd : 0 < d) :
      4 * d ∈ Finset.Icc 1 (qSim.eval (d * x.length)) := by
    have h1x : 1 ≤ x.length := P.one_le_length_of_mem hx
    simp only [Finset.mem_Icc, qSim, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    constructor
    · omega
    · nlinarith
  -- Assemble all conclusions.
  refine ⟨S, pSim, qSim, ?_, ?_, ?_⟩
  · -- Part 1: `IsCorrectAutomatizer P 4 (fun n d => exp (-m n d / 48)) S`.
    rw [isCorrectAutomatizer_iff]
    refine ⟨by norm_num, fun _ _ _ => Real.exp_pos _, ?_, ?_, ?_⟩
    · rw [divergesOrAccepts_iff]
      intro x d _ t final hmem hhalt
      exact hdiv (x, d) t final hmem hhalt
    · -- Completeness on `x ∈ P.lang`.
      intro x hx d hd
      have haccW : acceptProb W x (4 * d) = 1 := hW.2.2.2.1 x hx (4 * d) (by omega)
      have hmk : 0 < m x.length d := hm_pos x.length d hd
      refine le_antisymm (acceptProb_le_one S x d) ?_
      -- Show `1 - ε ≤ acceptProb S x d` for every `ε > 0`.
      by_contra hlt
      push Not at hlt
      have hreal_lt : (acceptProb S x d).toReal < 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      set δ : ℝ := (1 - (acceptProb S x d).toReal) / (2 * (m x.length d : ℝ))
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt_one : δ < 1 := by
        have hnonneg : 0 ≤ (acceptProb S x d).toReal := ENNReal.toReal_nonneg
        have hden : (1 : ℝ) < 2 * (m x.length d : ℝ) := by
          have : (1 : ℝ) ≤ (m x.length d : ℝ) := by exact_mod_cast hmk
          linarith
        have hnum : 1 - (acceptProb S x d).toReal ≤ 1 := by linarith
        exact (div_lt_one (by positivity)).mpr (by linarith)
      obtain ⟨r, hr⟩ := exists_stopProbLe_ge_of_acceptProb_eq_one x (4 * d) haccW (p := 1 - δ)
        (by linarith)
      rw [← acceptProbLe_eq_stopProbLe hW.2.2.1 x (by omega : 0 < 4 * d) r] at hr
      have hall_le : (qAt x d r true) ^ m x.length d ≤ hitProb round r (init (x, d)) := by
        rw [hhit_init x hd r]
        have hsing : (PMF.pi fun _ : Fin (m x.length d) => qAt x d r) (fun _ => true) =
            (qAt x d r true) ^ m x.length d := by
          simp [PMF.pi_apply]
        rw [← hsing, ← PMF.toOuterMeasure_apply_singleton]
        refine MeasureTheory.measure_mono fun v hv => ?_
        rw [Set.mem_singleton_iff] at hv
        subst hv
        simp only [Set.mem_ofPred_eq, Bool.toNat_true, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have hpow_le : (1 - δ) ^ m x.length d ≤ (acceptProb S x d).toReal := by
        have h1 : ENNReal.ofReal ((1 - δ) ^ m x.length d) ≤ (qAt x d r true) ^ m x.length d := by
          rw [hqAt_true, ENNReal.ofReal_pow (by linarith)]
          refine pow_le_pow_left' ?_ _
          rw [← ENNReal.ofReal_toReal (acceptProbLe_ne_top W x (4 * d) r)]
          exact ENNReal.ofReal_le_ofReal hr
        have h2 : hitProb round r (init (x, d)) ≤ acceptProb S x d :=
          ((hlow (x, d) r).trans_eq (acceptProbLe_eq S x d _).symm).trans
            (acceptProbLe_le_acceptProb S x d _)
        have h3 := ENNReal.toReal_mono (acceptProb_ne_top S x d) (h1.trans (hall_le.trans h2))
        rwa [ENNReal.toReal_ofReal (by positivity)] at h3
      have hbern := one_sub_mul_le_pow_real hδ_pos.le hδ_lt_one.le (m x.length d)
      have hmδ : (m x.length d : ℝ) * δ = (1 - (acceptProb S x d).toReal) / 2 := by
        dsimp only [δ]
        have hm_ne : (m x.length d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk.ne'
        field_simp
      linarith
    · -- Soundness: `(4, exp (-m n d / 48))`-correctness.
      intro n d hd
      have hmk : 0 < m n d := hm_pos n d hd
      have hW_corr := hW.2.2.2.2 n (4 * d) (by omega)
      have hsub : {r | Real.exp (-(m n d : ℝ) / 48) < (acceptProb S r d).toReal} ∩
            (P.ens.dist n).support ⊆
          {r | (1 / 4 : ℝ) < (acceptProb W r (4 * d)).toReal} := by
        intro r ⟨hr_err, hr_sup⟩
        have hr_len : r.length = n := P.ens.length_eq n r hr_sup
        by_contra hle
        simp only [Set.mem_ofPred_eq, not_lt] at hle
        let qInf : PMF Bool :=
          ⟨fun b => if b then acceptProb W r (4 * d) else 1 - acceptProb W r (4 * d), by
            convert hasSum_fintype _ using 1
            rw [Fintype.sum_bool]
            simp only [↓reduceIte, Bool.false_eq_true]
            exact (add_tsub_cancel_of_le (acceptProb_le_one W r (4 * d))).symm⟩
        have hqInf_true : qInf true = acceptProb W r (4 * d) := rfl
        have hhit_le (k : ℕ) : hitProb round k (init (r, d)) ≤
            (PMF.pi fun _ : Fin (m n d) => qInf).toOuterMeasure
              {v | 3 * m n d ≤ 8 * ∑ i : Fin (m n d), (v i).toNat} := by
          rw [hhit_init r hd k, hr_len]
          refine pi_bool_toOuterMeasure_mono (fun _ => ?_) fun a b hab ha => ?_
          · rw [hqAt_true, hqInf_true]
            exact acceptProbLe_le_acceptProb W r (4 * d) k
          · have hsum : ∑ i : Fin (m n d), (a i).toNat ≤ ∑ i : Fin (m n d), (b i).toNat := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi := hab i
              cases ha' : a i <;> cases hb' : b i
              · simp
              · simp
              · rw [ha', hb'] at hi; exact Bool.noConfusion (hi rfl)
              · simp
            exact (Set.mem_ofPred_eq.mp ha).trans (Nat.mul_le_mul_left 8 hsum)
        have hS_le : acceptProb S r d ≤
            (PMF.pi fun _ : Fin (m n d) => qInf).toOuterMeasure
              {v | 3 * m n d ≤ 8 * ∑ i : Fin (m n d), (v i).toNat} := by
          rw [acceptProb_eq_iSup]
          refine iSup_le fun t => ?_
          refine (acceptProbLe_le_stopProbLe S r d t).trans ?_
          rw [stopProbLe_eq]
          exact (hup (r, d) t).trans (by rw [hitProbSup_eq_iSup]; exact iSup_le hhit_le)
        have hset : {v : Fin (m n d) → Bool | 3 * m n d ≤ 8 * ∑ i : Fin (m n d), (v i).toNat} =
            {v : Fin (m n d) → Bool | (3 : ℝ) * (m n d : ℝ) / 8 ≤
              ∑ i : Fin (m n d), if v i then (1 : ℝ) else 0} := by
          ext v
          have hcast : ((∑ i : Fin (m n d), (v i).toNat : ℕ) : ℝ) =
              ∑ i : Fin (m n d), if v i then (1 : ℝ) else 0 := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
          simp only [Set.mem_ofPred_eq, ← hcast, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
          constructor
          · intro h; have : (3 * m n d : ℝ) ≤ (8 * ∑ i, (v i).toNat : ℝ) := by exact_mod_cast h
            linarith
          · intro h
            have : (3 * m n d : ℝ) ≤ ((∑ i, (v i).toNat) * 8 : ℝ) := by linarith
            have : 3 * m n d ≤ (∑ i, (v i).toNat) * 8 := by exact_mod_cast this
            omega
        have hlt_exp : ((PMF.pi fun _ : Fin (m n d) => qInf).toOuterMeasure
            {v | 3 * m n d ≤ 8 * ∑ i : Fin (m n d), (v i).toNat}).toReal <
            Real.exp (-(m n d : ℝ) / 48) := by
          rw [hset]
          exact amplification_upper_lt hmk qInf (by rwa [hqInf_true])
        have hS_real := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hS_le
        exact not_lt_of_ge (hS_real.trans hlt_exp.le) hr_err
      have hmeas_eq : (P.ens.dist n).toOuterMeasure
            {r | Real.exp (-(m n d : ℝ) / 48) < (acceptProb S r d).toReal} =
          (P.ens.dist n).toOuterMeasure
            ({r | Real.exp (-(m n d : ℝ) / 48) < (acceptProb S r d).toReal} ∩
              (P.ens.dist n).support) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun r => ?_
        by_cases hsup : r ∈ (P.ens.dist n).support
        · simp [Set.indicator_apply, hsup]
        · have hz := (PMF.apply_eq_zero_iff _ _).mpr hsup
          simp [Set.indicator_apply, hz]
      have hle_m : ((P.ens.dist n).toOuterMeasure
            {r | Real.exp (-(m n d : ℝ) / 48) < (acceptProb S r d).toReal}).toReal ≤
          ((P.ens.dist n).toOuterMeasure
            {r | (1 / 4 : ℝ) < (acceptProb W r (4 * d)).toReal}).toReal := by
        rw [hmeas_eq]
        exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
      have hW_corr' : ((P.ens.dist n).toOuterMeasure
            {r | (1 / 4 : ℝ) < (acceptProb W r (4 * d)).toReal}).toReal <
          1 / (4 * (d : ℝ)) := by
        simpa only [one_mul, Nat.cast_mul, Nat.cast_ofNat] using hW_corr
      exact hle_m.trans_lt hW_corr'
  · -- Part 2: `Simulates P S W` (holds for ALL `m ≥ 1`).
    rw [simulates_iff]
    refine ⟨pSim, qSim, fun x hx d hd => ?_⟩
    have haccW : acceptProb W x (4 * d) = 1 := hW.2.2.2.1 x hx (4 * d) (by omega)
    let r := medianTime W x (4 * d)
    have hr_half : (1 / 2 : ℝ) ≤ (qAt x d r true).toReal := by
      rw [hqAt_true, acceptProbLe_eq_stopProbLe hW.2.2.1 x (by omega)]
      exact medianTime_spec haccW
    have hhit_half : (1 / 2 : ℝ) ≤ (hitProb round r (init (x, d))).toReal := by
      rw [hhit_init x hd r]
      exact half_le_pi_bernoulli_ge_three_eighths (hm_pos x.length d hd) (qAt x d r) hr_half
    have hS_half : (1 / 2 : ℝ) ≤
        (stopProbLe S x d (Tpoly.eval ((autInput (x, d)).length + r))).toReal :=
      hhit_half.trans (ENNReal.toReal_mono (stopProbLe_ne_top S x d _)
        (((hlow (x, d) r).trans_eq (acceptProbLe_eq S x d _).symm).trans
          (acceptProbLe_le_stopProbLe S x d _)))
    have hmed_le : medianTime S x d ≤ Tpoly.eval ((autInput (x, d)).length + r) :=
      medianTime_le_of_le hS_half
    exact (hmed_le.trans (htime_le x hx hd)).trans
      (Finset.le_sup (f := fun d' => pSim.eval (medianTime W x d' * x.length * d))
        (h4d_mem x hx hd))
  · -- Part 3: Strong simulation bound for `probTime S (1 - exp (-m(|x|, d) / 64))`.
    intro x hx d hd
    have haccW : acceptProb W x (4 * d) = 1 := hW.2.2.2.1 x hx (4 * d) (by omega)
    have hmk : 0 < m x.length d := hm_pos x.length d hd
    let r := medianTime W x (4 * d)
    have hr_half : (1 / 2 : ℝ) ≤ (qAt x d r true).toReal := by
      rw [hqAt_true, acceptProbLe_eq_stopProbLe hW.2.2.1 x (by omega)]
      exact medianTime_spec haccW
    have hset_compl :
        {v : Fin (m x.length d) → Bool | 3 * m x.length d ≤
            8 * ∑ i : Fin (m x.length d), (v i).toNat}ᶜ =
        {v : Fin (m x.length d) → Bool |
            ∑ i : Fin (m x.length d), (if v i then (1 : ℝ) else 0) <
              (3 : ℝ) * (m x.length d : ℝ) / 8} := by
      ext v
      have hcast : ((∑ i : Fin (m x.length d), (v i).toNat : ℕ) : ℝ) =
          ∑ i : Fin (m x.length d), if v i then (1 : ℝ) else 0 := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hcast,
        lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      constructor
      · intro h
        have : (8 * ∑ i, (v i).toNat : ℝ) < (3 * m x.length d : ℝ) := by exact_mod_cast h
        linarith
      · intro h
        have : ((∑ i, (v i).toNat) * 8 : ℝ) < (3 * m x.length d : ℝ) := by linarith
        have : (∑ i, (v i).toNat) * 8 < 3 * m x.length d := by exact_mod_cast this
        omega
    have hlow_fail : ((PMF.pi fun _ : Fin (m x.length d) => qAt x d r).toOuterMeasure
        {v | 3 * m x.length d ≤ 8 * ∑ i : Fin (m x.length d), (v i).toNat}ᶜ).toReal <
        Real.exp (-(m x.length d : ℝ) / 64) := by
      rw [hset_compl]
      exact amplification_lower_lt hmk (qAt x d r) hr_half
    have hsum1 := PMF.toOuterMeasure_toReal_add_compl
      (PMF.pi fun _ : Fin (m x.length d) => qAt x d r)
      {v | 3 * m x.length d ≤ 8 * ∑ i : Fin (m x.length d), (v i).toNat}
    have hhit_ge : 1 - Real.exp (-(m x.length d : ℝ) / 64) ≤
        (hitProb round r (init (x, d))).toReal := by
      rw [hhit_init x hd r]
      linarith
    have hS_ge : 1 - Real.exp (-(m x.length d : ℝ) / 64) ≤
        (stopProbLe S x d (Tpoly.eval ((autInput (x, d)).length + r))).toReal :=
      hhit_ge.trans (ENNReal.toReal_mono (stopProbLe_ne_top S x d _)
        (((hlow (x, d) r).trans_eq (acceptProbLe_eq S x d _).symm).trans
          (acceptProbLe_le_stopProbLe S x d _)))
    have hpt_le : probTime S (1 - Real.exp (-(m x.length d : ℝ) / 64)) x d ≤
        Tpoly.eval ((autInput (x, d)).length + r) :=
      probTime_le_of_le hS_ge
    exact (hpt_le.trans (htime_le x hx hd)).trans
      (Finset.le_sup (f := fun d' => pSim.eval (medianTime W x d' * x.length * d))
        (h4d_mem x hx hd))

end Papers.arxiv_0908_2707
